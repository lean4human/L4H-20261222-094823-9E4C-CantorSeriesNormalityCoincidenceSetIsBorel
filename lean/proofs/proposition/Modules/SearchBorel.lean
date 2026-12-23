import Limit

open Filter Topology

namespace CantorBorel

def fromWord (w : List ℕ) : Seq := fun n => w[n]?.getD 0

theorem truncate_tendsto (x : Seq) :
    Tendsto (fun n => fromWord (List.ofFn (fun i : Fin n => x i.val))) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  unfold fromWord
  have hi : i < n := by omega
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

def FiniteTests (q : Seq) (s : ℕ → Stat) (active : ℕ → Prop) (bad : Stat)
    (ε : ℝ) : Prop :=
  ∀ k : ℕ, ∃ T : ℕ, ∀ L : ℕ, ∃ (N : ℕ) (w : List ℕ),
    L ≤ N ∧ T ≤ N ∧ legal q (fromWord w) ∧
    (∀ n, T ≤ n → n ≤ N →
      ∀ i < k, active i → |(s i).error (fromWord w) n| < tolerance k * (s i).weight n) ∧
    ε * bad.weight N < |bad.error (fromWord w) N|

theorem finite_to_prefix {q : Seq} {s : ℕ → Stat} {active : ℕ → Prop} {bad : Stat} {ε : ℝ}
    (h : FiniteTests q s active bad ε) : ∃ T, PrefixTests q s active bad ε T := by
  classical
  choose T hT using h
  refine ⟨T, fun k L => ?_⟩
  obtain ⟨N,w,hL,hTN,hw,hgood,hbad⟩ := hT k L
  exact ⟨N,fromWord w,hL,hTN,hw,fun n h₁ h₂ i hi ha => (hgood n h₁ h₂ i hi ha).le,hbad.le⟩

theorem exists_bad_threshold {s : Stat} {x : Seq} (hd : Tendsto s.weight atTop atTop)
    (h : ¬ s.converges x) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ L, ∃ N ≥ L, (ε : ℝ) * s.weight N < |s.error x N| := by
  classical
  unfold Stat.converges at h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨δ,hδ,hdist⟩ := h
  obtain ⟨ε,hε,hlt⟩ := exists_rat_btwn hδ
  refine ⟨ε, by exact_mod_cast hε, fun L => ?_⟩
  obtain ⟨M,hM⟩ := diverge_eventually s hd 1
  obtain ⟨N,hN,h⟩ := hdist (max L M)
  have hw : 0 < s.weight N := lt_of_lt_of_le zero_lt_one (hM N ((le_max_right _ _).trans hN))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, le_div_iff₀ hw] at h
  exact ⟨N,(le_max_left _ _).trans hN,(mul_lt_mul_of_pos_right hlt hw).trans_le h⟩

theorem witness_to_finite {q : Seq} {s : ℕ → Stat} {active : ℕ → Prop} {bad : Stat}
    (basic : ∀ n, 2 ≤ q n)
    (cont : ∀ i n, Continuous (fun x => (s i).value x n))
    (bad_cont : ∀ n, Continuous (fun x => bad.value x n))
    (diverge : ∀ i, active i → Tendsto (s i).weight atTop atTop)
    (bad_diverge : Tendsto bad.weight atTop atTop)
    (x : Seq) (hx : legal q x) (good : ∀ i, active i → (s i).converges x)
    (hbad : ¬ bad.converges x) :
    ∃ ε : ℚ, 0 < ε ∧ FiniteTests q s active bad ε := by
  classical
  obtain ⟨ε,hε,dev⟩ := exists_bad_threshold bad_diverge hbad
  refine ⟨ε,hε,fun k => ?_⟩
  obtain ⟨T,hT⟩ := supremum_cutoffs k (fun i n =>
    active i → |(s i).error x n| < tolerance k * (s i).weight n) (by
      intro i hi
      by_cases ha : active i
      · obtain ⟨W,hW⟩ := diverge_eventually _ (diverge i ha) 1
        obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp (good i ha) (tolerance k) (tolerance_pos k)
        refine ⟨max W A, fun n hn _ => ?_⟩
        have wpos : 0 < (s i).weight n := zero_lt_one.trans_le (hW n ((le_max_left _ _).trans hn))
        have h := hA n ((le_max_right _ _).trans hn)
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos wpos, div_lt_iff₀ wpos] at h
        exact h
      · exact ⟨0,fun _ _ yes => (ha yes).elim⟩)
  refine ⟨T,fun L => ?_⟩
  obtain ⟨N,hN,hdev⟩ := dev (max L T)
  let cut (r : ℕ) := fromWord (List.ofFn (fun i : Fin r => x i.val))
  have tc : Tendsto cut atTop (𝓝 x) := truncate_tendsto x
  have tailTest (g : Seq → ℝ) (hg : Continuous g) (v : ℝ) (hp : g x < v) :
      ∀ᶠ r in atTop, g (cut r) < v :=
    (hg.continuousAt.tendsto.comp tc).eventually (gt_mem_nhds hp)
  have tailGood (n i : ℕ) (h₁ : T ≤ n) (h₂ : n ≤ N) (hi : i < k) (ha : active i) :
      ∀ᶠ r in atTop, |(s i).error (cut r) n| < tolerance k * (s i).weight n :=
    tailTest _ (((cont i n).sub continuous_const).abs) _ (hT n h₁ i hi ha)
  have tailBad : ∀ᶠ r in atTop, (ε : ℝ) * bad.weight N < |bad.error (cut r) N| :=
    ((bad_cont N).sub continuous_const).abs.continuousAt.tendsto.comp tc |>.eventually (lt_mem_nhds hdev)
  have box : ∀ᶠ r in atTop, ∀ n ∈ Finset.Icc T N, ∀ i ∈ Finset.range k,
      active i → |(s i).error (cut r) n| < tolerance k * (s i).weight n := by
    apply (eventually_all_finset _).mpr
    intro n hn
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases ha : active i
    · filter_upwards [tailGood n i (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
          (Finset.mem_range.mp hi) ha] with r hr
      exact fun _ => hr
    · exact Eventually.of_forall fun _ yes => (ha yes).elim
  obtain ⟨r,hgood,hbad'⟩ := (box.and tailBad).exists
  refine ⟨N,List.ofFn (fun i : Fin r => x i.val),(le_max_left _ _).trans hN,
    (le_max_right _ _).trans hN,?_,?_,hbad'⟩
  · intro i
    unfold fromWord
    by_cases hi : i < r
    · rw [List.getElem?_eq_getElem (by simpa using hi)]
      simpa using hx i
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)]
      have := basic i
      simp
      omega
  · intro n h₁ h₂ i hi ha
    exact hgood n (Finset.mem_Icc.mpr ⟨h₁,h₂⟩) i (Finset.mem_range.mpr hi) ha

end CantorBorel
