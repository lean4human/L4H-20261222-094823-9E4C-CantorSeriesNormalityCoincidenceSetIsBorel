import Glue

open Filter Topology

namespace CantorBorel

noncomputable def tolerance (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

theorem tolerance_anti : Antitone tolerance := by
  intro a b h
  unfold tolerance
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

def Small (s : ℕ → Stat) (active : ℕ → Prop) (k : ℕ) (x : Seq) (n : ℕ) : Prop :=
  ∀ i < k, active i → |(s i).error x n| ≤ tolerance k * (s i).weight n

def PrefixTests (q : Seq) (s : ℕ → Stat) (active : ℕ → Prop) (bad : Stat)
    (ε : ℝ) (T : ℕ → ℕ) : Prop :=
  ∀ k L, ∃ (N : ℕ) (x : Seq), L ≤ N ∧ T k ≤ N ∧ legal q x ∧
    (∀ n, T k ≤ n → n ≤ N → Small s active k x n) ∧
    ε * bad.weight N ≤ |bad.error x N|

variable {q : Seq} {s : ℕ → Stat} {active : ℕ → Prop} {bad : Stat}
variable {ε : ℝ}

structure Stage (q : Seq) (s : ℕ → Stat) (active : ℕ → Prop) (bad : Stat)
    (ε : ℝ) (T : ℕ → ℕ) (k : ℕ) where
  stop : ℕ
  stream : Seq
  valid : legal q stream
  stop_lb : k ≤ stop
  after_threshold : T (k + 1) ≤ stop
  good : ∀ i < k, active i → |(s i).error stream stop| ≤
    2 * tolerance k * (s i).weight stop
  ample : ∀ i < k, active i → (s i).errorBound + 1 ≤ tolerance k * (s i).weight stop
  bad_ample : k > 0 → bad.errorBound + 1 ≤ ε / 4 * bad.weight stop
  dev : k > 0 → 3 * ε / 4 * bad.weight stop ≤ |bad.error stream stop|

theorem supremum_cutoffs (r : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i < r, ∃ N, ∀ n ≥ N, P i n) :
    ∃ N, ∀ n ≥ N, ∀ i < r, P i n := by
  induction r with
  | zero => exact ⟨0, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ r ih =>
    obtain ⟨N,hn⟩ := ih (fun i hi => h i (hi.trans r.lt_succ_self))
    obtain ⟨M,hm⟩ := h r r.lt_succ_self
    refine ⟨max N M, fun n hnm i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hn n ((le_max_left _ _).trans hnm) i hlt
    · exact hm n ((le_max_right _ _).trans hnm)

noncomputable def seed (T : ℕ → ℕ) (x : Seq) (hx : legal q x) :
    Stage q s active bad ε T 0 where
  stop := T 1
  stream := x
  valid := hx
  stop_lb := Nat.zero_le _
  after_threshold := le_rfl
  good := fun i hi => (Nat.not_lt_zero i hi).elim
  ample := fun i hi => (Nat.not_lt_zero i hi).elim
  bad_ample := fun hk => (Nat.not_lt_zero _ hk).elim
  dev := fun hk => (Nat.not_lt_zero _ hk).elim

theorem choose_next (valid : ∀ i, (s i).local q) (bad_valid : bad.local q)
    (diverge : ∀ i, active i → Tendsto (s i).weight atTop atTop)
    (bad_diverge : Tendsto bad.weight atTop atTop) (pos : 0 < ε)
    (T : ℕ → ℕ) (tests : PrefixTests q s active bad ε T)
    (k : ℕ) (old : Stage q s active bad ε T k) :
    ∃ next : Stage q s active bad ε T (k+1), old.stop < next.stop ∧
      agreesBefore old.stream next.stream old.stop ∧
      ∀ i < k, active i → ∀ n, old.stop ≤ n → n ≤ next.stop →
        |(s i).error next.stream n| ≤ 6 * tolerance k * (s i).weight n := by
  classical
  let desired (i : ℕ) : ℝ := 2 * (s i).envelope * old.stop + (s i).errorBound + 1
  obtain ⟨B,hB⟩ := supremum_cutoffs (k+1) (fun i n =>
    active i → desired i ≤ tolerance (k+1) * (s i).weight n) (by
      intro i _
      by_cases ha : active i
      · obtain ⟨N,hN⟩ := diverge_eventually (s i) (diverge i ha) (desired i / tolerance (k+1))
        refine ⟨N, fun n hn _ => ?_⟩
        have hl := (div_le_iff₀ (tolerance_pos (k+1))).mp (hN n hn)
        simpa [mul_comm] using hl
      · exact ⟨0,fun _ _ yes => (ha yes).elim⟩)
  let badTarget := 2 * bad.envelope * old.stop + 2 * bad.errorBound + 1
  obtain ⟨C,hC⟩ := diverge_eventually bad bad_diverge (badTarget / (ε/4))
  let L := max (max B C) (max (old.stop+1) (T (k+2)))
  obtain ⟨N,x,hL,hT,hx,hgood,hbad⟩ := tests (k+1) L
  have cut : old.stop < N := by dsimp [L] at hL; omega
  have hB' : B ≤ N := by dsimp [L] at hL; omega
  have hC' : C ≤ N := by dsimp [L] at hL; omega
  have hT' : T (k+2) ≤ N := by dsimp [L] at hL; omega
  have later : k+1 ≤ N := by have := old.stop_lb; omega
  have badBound : badTarget ≤ ε/4 * bad.weight N := by
    have hh := (div_le_iff₀ (by positivity : 0 < ε/4)).mp (hC N hC')
    simpa [mul_comm] using hh
  let y := splice old.stream x old.stop
  have hy : legal q y := legal_splice old.stop old.valid hx
  have ample (i : ℕ) (hi : i < k+1) (ha : active i) :=
    hB N hB' i hi ha
  have oldEnv (i : ℕ) : 0 ≤ 2 * (s i).envelope * (old.stop : ℝ) := by
    have := (s i).envelope_nonnegative
    positivity
  have ygood (i : ℕ) (hi : i < k+1) (ha : active i) :
      |(s i).error y N| ≤ 2 * tolerance (k+1) * (s i).weight N := by
    have bound := ample i hi ha
    exact endpoint_good _ q (valid i) old.stream x old.valid hx _ _ cut.le _
      (hgood N hT le_rfl i hi ha) (by unfold desired at bound; linarith)
  have ybad : 3 * ε / 4 * bad.weight N ≤ |bad.error y N| := by
    have := bad.bound_nonnegative
    exact endpoint_bad _ q bad_valid old.stream x old.valid hx _ _ cut.le _ hbad
      (by unfold badTarget at badBound; linarith)
  refine ⟨⟨N,y,hy,later,hT',ygood,?_,?_,fun _ => ybad⟩,cut,?_,?_⟩
  · intro i hi ha
    have bound := ample i hi ha
    have pos := oldEnv i
    unfold desired at bound
    linarith
  · intro _
    have hb := bad.bound_nonnegative
    have he := bad.envelope_nonnegative
    have env : 0 ≤ 2 * bad.envelope * (old.stop : ℝ) := by positivity
    unfold badTarget at badBound
    linarith
  · intro n hn
    simp [y,splice,hn]
  · intro i hi ha n hn hnN
    have hm := old.after_threshold
    have hi' : i < k+1 := by omega
    have a := hgood n (hm.trans hn) hnN i hi' ha
    have b := hgood old.stop hm (hn.trans hnN) i hi' ha
    have c := old.good i hi ha
    have d := old.ample i hi ha
    have monot := (s i).weight_monotone hn
    have ant := tolerance_anti (Nat.le_succ k)
    have wp := (s i).weight_nonnegative n
    have wn := (s i).weight_nonnegative old.stop
    have e₁ := mul_le_mul_of_nonneg_right ant wp
    have e₂ := mul_le_mul_of_nonneg_right ant wn
    have e₃ := mul_le_mul_of_nonneg_left monot (tolerance_pos k).le
    have mid := error_mid _ q (valid i) old.stream x old.valid hx _ _ hn
    dsimp [y]
    change tolerance (k+1) * (s i).weight n ≤ tolerance k * (s i).weight n at e₁
    change tolerance (k+1) * (s i).weight old.stop ≤ tolerance k * (s i).weight old.stop at e₂
    have boundc : 2 * (tolerance k * (s i).weight old.stop) ≤
        2 * (tolerance k * (s i).weight n) := mul_le_mul_of_nonneg_left e₃ (by norm_num)
    nlinarith only [mid,a.trans e₁,b.trans (e₂.trans e₃),c,d,e₃,boundc,
      mul_nonneg (tolerance_pos k).le wp]

end CantorBorel
