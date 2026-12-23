import HingeStat

open Filter Topology MeasureTheory Set

namespace CantorBorel

noncomputable def rawFreq (y : ℕ → ℝ) (b : ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, if y j < b then (1:ℝ) else 0) / N

theorem rawFreq_range (y : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    0 ≤ rawFreq y b N ∧ rawFreq y b N ≤ 1 := by
  unfold rawFreq
  constructor
  · apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  · by_cases h : N = 0
    · simp [h]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
      rw [one_mul]
      calc
        (∑ j ∈ Finset.range N, if y j < b then (1:ℝ) else 0) ≤
            ∑ _j ∈ Finset.range N, (1:ℝ) :=
          Finset.sum_le_sum (fun j _ => by split_ifs <;> norm_num)
        _ = N := by simp

theorem rawFreq_eq (y : ℕ → ℝ) (b : ℝ) (N : ℕ) (h : ∀ j, Int.fract (y j) = y j) :
    rawFreq y b N = frequency y b N := by
  unfold rawFreq frequency
  simp_rw [h]
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> norm_num

theorem step_integrable (t a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => if t < x then (1:ℝ) else 0) volume a b := by
  have h : Measurable (fun x : ℝ => if t < x then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  apply intervalIntegrable_iff.mpr
  let : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_Ioc_lt_top⟩
  apply Integrable.mono' (g := fun _ : ℝ => (1:ℝ)) (integrable_const _)
    h.aestronglyMeasurable
  exact Eventually.of_forall fun x => by split_ifs <;> norm_num

theorem hinge_integral (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (∫ z in 0..b, if t < z then (1:ℝ) else 0) = hinge b t := by
  by_cases h : b ≤ t
  · have eq : (∫ z in 0..b, if t < z then (1:ℝ) else 0) = ∫ _ in 0..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb
      intro z hz
      simp only [ite_eq_right (not_lt_of_ge (hz.2.le.trans h))]
    rw [eq]
    simp [hinge,max_eq_left (by linarith : b-t ≤ 0)]
  · have htb := lt_of_not_ge h
    have eq₀ : (∫ z in 0..t, if t < z then (1:ℝ) else 0) = ∫ _ in 0..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro z hz
      simp only [ite_eq_right (not_lt_of_ge hz.2.le)]
    have eq₁ : (∫ z in t..b, if t < z then (1:ℝ) else 0) = ∫ _ in t..b, (1:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le htb.le
      intro z hz
      simp only [ite_eq_left hz.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals (step_integrable t 0 t)
      (step_integrable t t b),eq₀,eq₁]
    simp [hinge,max_eq_right (by linarith : 0 ≤ b-t)]

theorem integral_rawFreq (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) :
    (∫ z in 0..b, rawFreq y z N) = (∑ j ∈ Finset.range N, hinge b (y j)) / N := by
  unfold rawFreq
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl (fun j _ => hinge_integral b (y j) hb (hy j))
  · exact fun j _ => step_integrable (y j) 0 b

theorem raw_meas (y : ℕ → ℝ) (N : ℕ) : Measurable (fun b => rawFreq y b N) := by
  apply Measurable.div _ measurable_const
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem cdf_to_hinge (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → Tendsto (fun N => rawFreq y b N) atTop (𝓝 b))
    (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun N => (∑ j ∈ Finset.range N, hinge b (y j)) / (N:ℝ)) atTop (𝓝 (b^2/2)) := by
  have him :
      Tendsto (fun N => ∫ z in 0..b, rawFreq y z N) atTop (𝓝 (∫ z in 0..b,z)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall (fun N => (raw_meas y N).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro N
      apply Eventually.of_forall
      intro z _
      rw [Real.norm_eq_abs,abs_of_nonneg (rawFreq_range y z N).1]
      exact (rawFreq_range y z N).2
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro z hz
      rw [uIoc_of_le hb] at hz
      exact h z hz.1.le (hz.2.trans hb')
  simp_rw [integral_rawFreq y hy b hb,integral_id,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at him
  exact him

theorem hinge_upper (b c t : ℝ) (h : b < c) :
    (if t < b then (1:ℝ) else 0) ≤ (hinge c t - hinge b t)/(c-b) := by
  have hp : 0 < c-b := sub_pos.mpr h
  apply (le_div_iff₀ hp).mpr
  by_cases ht : t < b
  · simp [ht,hinge,max_eq_right (by linarith : 0 ≤ c-t),max_eq_right (by linarith : 0 ≤ b-t)]
  · simp [ht,hinge,max_eq_left (by linarith : b-t ≤ 0)]

theorem hinge_lower (a b t : ℝ) (h : a < b) :
    (hinge b t - hinge a t)/(b-a) ≤ (if t < b then (1:ℝ) else 0) := by
  have hp : 0 < b-a := sub_pos.mpr h
  apply (div_le_iff₀ hp).mpr
  by_cases ht : t < b
  · simp only [ht,ite_true,one_mul,hinge,max_eq_right (by linarith : 0 ≤ b-t)]
    have hmax := le_max_right (0:ℝ) (a-t)
    linarith
  · have h₁ : a-t ≤ 0 := by linarith
    have h₂ : b-t ≤ 0 := by linarith
    simp [ht,hinge,max_eq_left h₁,max_eq_left h₂]

theorem raw_bounded_by_hinge (y : ℕ → ℝ) (a b : ℝ) (h : a < b) (N : ℕ) :
    ((∑ j ∈ Finset.range N, hinge b (y j)) / (N:ℝ) -
      (∑ j ∈ Finset.range N, hinge a (y j)) / (N:ℝ))/(b-a) ≤ rawFreq y b N ∧
    rawFreq y a N ≤ ((∑ j ∈ Finset.range N, hinge b (y j)) / (N:ℝ) -
      (∑ j ∈ Finset.range N, hinge a (y j)) / (N:ℝ))/(b-a) := by
  let F (j : ℕ) := (hinge b (y j)-hinge a (y j))/(b-a)
  have eq : ((∑ j ∈ Finset.range N, hinge b (y j)) / (N:ℝ) -
      (∑ j ∈ Finset.range N, hinge a (y j)) / (N:ℝ))/(b-a) =
      (∑ j ∈ Finset.range N, F j)/(N:ℝ) := by
    rw [show ∑ j ∈ Finset.range N,F j =
      (∑ j ∈ Finset.range N, (hinge b (y j)-hinge a (y j)))/(b-a) by
        unfold F
        rw [Finset.sum_div]]
    rw [Finset.sum_sub_distrib]
    ring
  rw [eq]
  constructor
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => hinge_lower a b (y j) h) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun j _ => hinge_upper a b (y j) h) (Nat.cast_nonneg _)

end CantorBorel
