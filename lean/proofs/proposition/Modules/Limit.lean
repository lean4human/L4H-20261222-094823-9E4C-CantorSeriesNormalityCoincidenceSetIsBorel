import Construct

open Filter Topology

namespace CantorBorel

variable {q : Seq} {s : ℕ → Stat} {active : ℕ → Prop} {bad : Stat} {ε : ℝ}

theorem mid_final (stat : Stat) (q : Seq) (hl : stat.local q)
    (a b : Seq) (ha : legal q a) (hb : legal q b) (n m : ℕ) (hnm : n ≤ m)
    (agree : agreesBefore a b m) (d : ℝ)
    (hsmall : |stat.error a n| ≤ d * stat.weight n)
    (hbig : stat.errorBound ≤ d * stat.weight n) :
    |stat.error b n| ≤ 2 * d * stat.weight n := by
  have h := error_of_agree stat q hl a b ha hb m n agree hnm
  have t := abs_add_le (stat.error b n - stat.error a n) (stat.error a n)
  rw [sub_add_cancel] at t
  linarith

noncomputable def stages {T : ℕ → ℕ}
    (step : ∀ k (old : Stage q s active bad ε T k),
      ∃ next : Stage q s active bad ε T (k+1), old.stop < next.stop ∧
        agreesBefore old.stream next.stream old.stop ∧
        ∀ i < k, active i → ∀ n, old.stop ≤ n → n ≤ next.stop →
          |(s i).error next.stream n| ≤ 6 * tolerance k * (s i).weight n)
    (start : Stage q s active bad ε T 0) : (k : ℕ) → Stage q s active bad ε T k
  | 0 => start
  | k+1 => Classical.choose (step k (stages step start k))

theorem prefix_witness (valid : ∀ i, (s i).local q) (bad_valid : bad.local q)
    (diverge : ∀ i, active i → Tendsto (s i).weight atTop atTop)
    (bad_diverge : Tendsto bad.weight atTop atTop) (pos : 0 < ε)
    (T : ℕ → ℕ) (tests : PrefixTests q s active bad ε T) :
    ∃ x : Seq, legal q x ∧ (∀ i, active i → (s i).converges x) ∧ ¬ bad.converges x := by
  classical
  obtain ⟨_,x₀,_,_,hx₀,_,_⟩ := tests 0 0
  let step (k : ℕ) (old : Stage q s active bad ε T k) :=
    choose_next valid bad_valid diverge bad_diverge pos T tests k old
  let S := stages step (seed T x₀ hx₀)
  have steps (k : ℕ) : (S k).stop < (S (k+1)).stop ∧
      agreesBefore (S k).stream (S (k+1)).stream (S k).stop ∧
      ∀ i < k, active i → ∀ n, (S k).stop ≤ n → n ≤ (S (k+1)).stop →
        |(s i).error (S (k+1)).stream n| ≤ 6 * tolerance k * (s i).weight n :=
    by simpa only [S, stages] using Classical.choose_spec (step k (S k))
  have increasing : StrictMono (fun k => (S k).stop) :=
    strictMono_nat_of_lt_succ fun k => (steps k).1
  let x (j : ℕ) := (S (j+1)).stream j
  have legal_x : legal q x := fun j => (S (j+1)).valid j
  have agree (i j : ℕ) (hij : i ≤ j) : agreesBefore (S i).stream (S j).stream (S i).stop := by
    induction j, hij using Nat.le_induction with
    | base => intro n _; rfl
    | succ j hij ih =>
      intro n hn
      exact (ih n hn).trans ((steps j).2.1 n (hn.trans_le (increasing.monotone hij)))
  have to_x (k : ℕ) : agreesBefore (S k).stream x (S k).stop := by
    intro n hn
    by_cases h : k ≤ n+1
    · exact agree k (n+1) h n hn
    · have h' : n+1 ≤ k := by omega
      have small : n < (S (n+1)).stop := by have := (S (n+1)).stop_lb; omega
      exact (agree (n+1) k h' n small).symm
  refine ⟨x,legal_x,?_,?_⟩
  · intro i hi
    unfold Stat.converges
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K,hK⟩ := exists_nat_gt (7/δ)
    let J := max K (i+1)
    refine ⟨(S J).stop, fun n hn => ?_⟩
    have hit : ∃ j, n < (S j).stop :=
      ⟨n+1, by have := (S (n+1)).stop_lb; omega⟩
    let u := Nat.find hit
    have hu : n < (S u).stop := Nat.find_spec hit
    have huJ : J < u := by
      by_contra! h
      exact (not_lt_of_ge ((increasing.monotone h).trans hn)) hu
    let k := u-1
    have ku : k+1 = u := by dsimp [k]; omega
    have hkn : (S k).stop ≤ n := by
      apply le_of_not_gt
      exact Nat.find_min hit (by omega)
    have hun : n ≤ (S (k+1)).stop := by rw [ku]; exact hu.le
    have hi' : i < k := by dsimp [J,k] at *; omega
    have hk : K ≤ k := by dsimp [J,k] at *; omega
    have shift := error_of_agree (s i) q (valid i) (S (k+1)).stream x
      (S (k+1)).valid legal_x (S (k+1)).stop n (to_x _) hun
    have small := (steps k).2.2 i hi' hi n hkn hun
    have ample := (S k).ample i hi' hi
    have wm := mul_le_mul_of_nonneg_left ((s i).weight_monotone hkn) (tolerance_pos k).le
    have hpos : 0 < (s i).weight n := by
      have hB := (s i).bound_nonnegative
      by_contra! nonpos
      have hnpos := (s i).weight_nonnegative n
      have wz : (s i).weight n = 0 := le_antisymm nonpos hnpos
      rw [wz, mul_zero] at wm
      linarith
    have tri := abs_add_le ((s i).error x n - (s i).error (S (k+1)).stream n)
      ((s i).error (S (k+1)).stream n)
    rw [sub_add_cancel] at tri
    have total : |(s i).error x n| ≤ 7 * tolerance k * (s i).weight n := by linarith
    have smallδ : 7 * tolerance k < δ := by
      unfold tolerance
      have hK' := (div_lt_iff₀ hδ).mp hK
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
      nlinarith only [hK',mul_le_mul_of_nonneg_right hk' hδ.le,hδ]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos]
    apply (div_lt_iff₀ hpos).mpr
    exact total.trans_lt (mul_lt_mul_of_pos_right smallδ hpos)
  · intro converges
    unfold Stat.converges at converges
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp converges (ε/2) (by positivity)
    let k := N+1
    let m := (S k).stop
    have kpos : 0 < k := by dsimp [k]; omega
    have hn : N ≤ m := by have := (S k).stop_lb; dsimp [k,m] at *; omega
    have hc := hN m hn
    have ample := (S k).bad_ample kpos
    have badDev := (S k).dev kpos
    have nearby := error_of_agree bad q bad_valid (S k).stream x
      (S k).valid legal_x m m (to_x k) le_rfl
    have hpos : 0 < bad.weight m := by
      have hB := bad.bound_nonnegative
      by_contra! npos
      have hz := le_antisymm npos (bad.weight_nonnegative m)
      change bad.errorBound + 1 ≤ ε / 4 * bad.weight m at ample
      rw [hz,mul_zero] at ample
      linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hc
    have tri := abs_sub ((bad.error x m) - (bad.error (S k).stream m)) (bad.error x m)
    rw [sub_sub_cancel_left, abs_neg] at tri
    change bad.errorBound + 1 ≤ ε/4 * bad.weight m at ample
    change 3*ε/4*bad.weight m ≤ |bad.error (S k).stream m| at badDev
    linarith

end CantorBorel
