import Joint

open Filter Topology

namespace CantorBorel


noncomputable def frequency (y : ℕ → ℝ) (b : ℝ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (fun n => Int.fract (y n) < b)).card : ℝ) / N

theorem freq_mono (y : ℕ → ℝ) (N : ℕ) : Monotone (fun b => frequency y b N) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : (Finset.range N).filter (fun n => Int.fract (y n) < a) ⊆
      (Finset.range N).filter (fun n => Int.fract (y n) < b) := by
    intro n hn
    obtain ⟨hN,ha⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hN,ha.trans_le hab⟩
  exact_mod_cast Finset.card_le_card sub

theorem interval_diff (y : ℕ → ℝ) (a b : ℝ) (N : ℕ) (hab : a ≤ b) :
    (((Finset.range N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ)
      / N = frequency y b N - frequency y a N := by
  let low := (Finset.range N).filter (fun n => Int.fract (y n) < a)
  let up := (Finset.range N).filter (fun n => Int.fract (y n) < b)
  have hsub : low ⊆ up := fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.trans_le hab⟩
  have eq : (Finset.range N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b) =
      up \ low := by
    ext n
    simp only [low, up, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hm,ha,hb⟩
      exact ⟨⟨hm,hb⟩, fun h => (not_lt_of_ge ha) h.2⟩
    · rintro ⟨⟨hm,hb⟩,hn⟩
      exact ⟨hm,le_of_not_gt (fun h => hn ⟨hm,h⟩),hb⟩
  rw [eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  simp [frequency, low, up, sub_div]

theorem cdf_rational (y : ℕ → ℝ) :
    IsUniformlyDistributedModOne y ↔
      ∀ b : ℚ, 0 ≤ b → b ≤ 1 → Tendsto (frequency y b) atTop (𝓝 (b : ℝ)) := by
  constructor
  · intro h b h0 h1
    by_cases bz : b = 0
    · subst b
      have eq : frequency y (0 : ℝ) = fun _ => 0 := by
        funext n
        simp [frequency, not_lt_of_ge (Int.fract_nonneg _)]
      simp [eq]
    · have hb : (0 : ℝ) < b := by exact_mod_cast lt_of_le_of_ne h0 (Ne.symm bz)
      have hh (N : ℕ) :
          (((Finset.range N).filter (fun n => 0 ≤ Int.fract (y n) ∧
             Int.fract (y n) < (b : ℝ))).card : ℝ) / N = frequency y b N := by
        unfold frequency
        simp [Int.fract_nonneg]
      have hu := h 0 (b : ℝ) le_rfl hb (by exact_mod_cast h1)
      simp only [hh, sub_zero] at hu
      exact hu
  · intro rat
    have all (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
        Tendsto (frequency y b) atTop (𝓝 b) := by
      rcases h0.eq_or_lt with heq | h0
      · rw [← heq]
        exact_mod_cast rat 0 le_rfl (by decide)
      rcases h1.eq_or_lt with heq | h1
      · rw [heq]
        exact_mod_cast rat 1 (by decide) le_rfl
      rw [Metric.tendsto_atTop]
      intro ε he
      obtain ⟨l, hl0, hlb⟩ := exists_rat_btwn (max_lt h0 (by linarith) :
        max 0 (b - ε/2) < b)
      obtain ⟨u, hub, hu1⟩ := exists_rat_btwn (lt_min h1 (by linarith) :
        b < min 1 (b + ε/2))
      have hl0' : (0 : ℝ) ≤ l := (le_max_left _ _).trans hl0.le
      have hu1' : (u : ℝ) ≤ 1 := hu1.le.trans (min_le_left _ _)
      have lclose : b - ε/2 < (l : ℝ) := (le_max_right _ _).trans_lt hl0
      have uclose : (u : ℝ) < b + ε/2 := hu1.trans_le (min_le_right _ _)
      have ql := rat l (by exact_mod_cast hl0') (by exact_mod_cast hlb.le.trans h1.le)
      have qu := rat u (by exact_mod_cast h0.le.trans hub.le) (by exact_mod_cast hu1')
      obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp ql (ε/2) (by positivity)
      obtain ⟨U,hU⟩ := Metric.tendsto_atTop.mp qu (ε/2) (by positivity)
      refine ⟨max L U, fun n hn => ?_⟩
      have ll := hL n ((le_max_left _ _).trans hn)
      have uu := hU n ((le_max_right _ _).trans hn)
      have hl := freq_mono y n hlb.le
      have hu := freq_mono y n hub.le
      rw [Real.dist_eq, abs_lt] at ll uu ⊢
      constructor <;> linarith [ll.1, uu.2]
    intro a b ha hab hb
    have eq (N : ℕ) := interval_diff y a b N hab.le
    simp_rw [eq]
    exact (all b (ha.trans hab.le) hb).sub (all a ha (hab.le.trans hb))

theorem meas_freq (b : ℝ) (N : ℕ) :
    Measurable (fun p : Par =>
      frequency (fun n => cantorPrefixProduct p.1 (n + 1) * cantorSeriesValue p.1 p.2) b N) := by
  let terms (n : ℕ) (p : Par) := cantorPrefixProduct p.1 (n + 1) * cantorSeriesValue p.1 p.2
  have hm (n : ℕ) : Measurable (terms n) :=
    ((meas_prefix (n+1)).comp measurable_fst).mul meas_value
  have eq (p : Par) : frequency (fun n => terms n p) b N =
      (∑ n ∈ Finset.range N, if Int.fract (terms n p) < b then 1 else 0) / (N : ℝ) := by
    unfold frequency
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    split <;> norm_num
  change Measurable (fun p : Par => frequency (fun n => terms n p) b N)
  simp_rw [eq]
  apply Measurable.div _ measurable_const
  exact Finset.measurable_sum _ fun n _ =>
    Measurable.ite (measurableSet_lt (hm n).fract measurable_const) measurable_const measurable_const

theorem distribution_borel : MeasurableSet {p : Par | IsCantorDistributionNormal p.1 p.2} := by
  let terms (p : Par) (n : ℕ) := cantorPrefixProduct p.1 (n + 1) * cantorSeriesValue p.1 p.2
  have eq : {p : Par | IsCantorDistributionNormal p.1 p.2} =
      ⋂ b : ℚ, {p : Par | 0 ≤ b → b ≤ 1 → Tendsto (frequency (terms p) b) atTop (𝓝 (b : ℝ))} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact cdf_rational (terms p)
  rw [eq]
  apply MeasurableSet.iInter
  intro b
  by_cases h0 : 0 ≤ b <;> by_cases h1 : b ≤ 1
  · simp only [h0,h1,true_implies]
    exact measurable_limit _ _ (meas_freq b) measurable_const
  all_goals simp [h0,h1]

end CantorBorel
