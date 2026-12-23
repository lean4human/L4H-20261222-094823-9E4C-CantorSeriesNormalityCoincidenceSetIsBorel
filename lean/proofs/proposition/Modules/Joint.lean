import NormalBorel

open Filter Topology

namespace CantorBorel


theorem allNat {α : Type*} [MeasurableSpace α] (P : ℕ → α → Prop)
    (hm : ∀ n, MeasurableSet {a | P n a}) : MeasurableSet {a | ∀ n, P n a} := by
  have eq : {a | ∀ n, P n a} = ⋂ n : ℕ, {a | P n a} := by ext; simp
  rw [eq]
  exact MeasurableSet.iInter hm

theorem someNat {α : Type*} [MeasurableSpace α] (P : ℕ → α → Prop)
    (hm : ∀ n, MeasurableSet {a | P n a}) : MeasurableSet {a | ∃ n, P n a} := by
  have eq : {a | ∃ n, P n a} = ⋃ n : ℕ, {a | P n a} := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion hm

theorem implication {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hp : MeasurableSet {a | P a}) (hq : MeasurableSet {a | Q a}) :
    MeasurableSet {a | P a → Q a} := by
  classical
  have eq : {a | P a → Q a} = {a | P a}ᶜ ∪ {a | Q a} := by ext; simp [imp_iff_not_or]
  rw [eq]
  exact hp.compl.union hq

theorem measurable_limit {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {a | Tendsto (fun n => f n a) atTop (𝓝 (g a))} := by
  have hlim (a : α) :
      Tendsto (fun n => f n a) atTop (𝓝 (g a)) ↔
        ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (f n a) (g a) < 1 / (k + 1 : ℝ) := by
    rw [Metric.tendsto_atTop]
    constructor
    · intro h k; exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
      obtain ⟨N,hN⟩ := h k
      refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hk' : 1 < ε * (k : ℝ) := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
      nlinarith
  have eq : {a | Tendsto (fun n => f n a) atTop (𝓝 (g a))} =
      {a | ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          dist (f n a) (g a) < 1 / (k + 1 : ℝ)} := by
    ext a; exact hlim a
  rw [eq]
  apply allNat
  intro k
  apply someNat
  intro N
  apply allNat
  intro n
  by_cases hn : N ≤ n
  · simpa only [hn, true_implies] using measurableSet_lt ((hf n).dist hg) measurable_const
  · simp [hn]

theorem measurable_divergence {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ)
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {a | Tendsto (fun n => f n a) atTop atTop} := by
  have eq : {a | Tendsto (fun n => f n a) atTop atTop} =
      {a | ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℝ) ≤ f n a} := by
    ext a
    change Tendsto (fun n => f n a) atTop atTop ↔ _
    rw [tendsto_atTop]
    constructor
    · intro h k; exact eventually_atTop.mp (h k)
    · intro h r
      obtain ⟨k,hk⟩ := exists_nat_gt r
      obtain ⟨N,hN⟩ := h k
      exact eventually_atTop.mpr ⟨N, fun n hn => hk.le.trans (hN n hn)⟩
  rw [eq]
  apply allNat
  intro k
  apply someNat
  intro N
  apply allNat
  intro n
  by_cases hn : N ≤ n
  · simpa only [hn, true_implies] using measurableSet_le measurable_const (hf n) (f := fun _ => (k : ℝ))
  · simp [hn]

theorem coordinate (n : ℕ) : Measurable (fun q : Seq => (q n : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (continuous_apply n).measurable

theorem meas_prefix (n : ℕ) : Measurable (fun q : Seq => cantorPrefixProduct q n) :=
  Finset.measurable_prod _ (fun i _ => coordinate i)

theorem meas_expectation (D : List ℕ) (n : ℕ) :
    Measurable (fun q : Seq => cantorBlockExpectation q D n) := by
  unfold cantorBlockExpectation
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite
  · have eq : {q : Seq | ∀ i : Fin D.length, D.get i < q (j + i)} =
      ⋂ i : Fin D.length, {q : Seq | D.get i < q (j + i)} := by ext q; simp
    rw [eq]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (continuous_apply _).measurable
  · exact measurable_const.div (Finset.measurable_prod _ fun i _ => coordinate (j + i))
  · exact measurable_const

theorem meas_count (D : List ℕ) (n : ℕ) :
    Measurable (fun x : Seq => (cantorBlockCount x D n : ℝ)) := by
  have eq (x : Seq) : (cantorBlockCount x D n : ℝ) =
      ∑ j ∈ Finset.range n, if ∀ i : Fin D.length, x (j + i) = D.get i then 1 else 0 := by
    rw [cantorBlockCount]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split <;> norm_num
  simp_rw [eq]
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {x : Seq | ∀ i : Fin D.length, x (j + i) = D.get i} =
      ⋂ i : Fin D.length, {x : Seq | x (j + i) = D.get i} := by ext x; simp
  rw [eq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (continuous_apply _).measurable measurable_const

theorem normal_borel : MeasurableSet {p : Par | IsCantorNormal p.1 p.2} := by
  have eq : {p : Par | IsCantorNormal p.1 p.2} =
      ⋂ D : List ℕ, {p : Par | D ≠ [] → Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
          Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n)
            atTop (𝓝 1)} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  rw [eq]
  apply MeasurableSet.iInter
  intro D
  by_cases hD : D ≠ []
  · have eqD : {p : Par | D ≠ [] → Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
          Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n)
            atTop (𝓝 1)} =
        {p : Par | Tendsto (cantorBlockExpectation p.1 D) atTop atTop →
          Tendsto (fun n => (cantorBlockCount p.2 D n : ℝ) / cantorBlockExpectation p.1 D n)
            atTop (𝓝 1)} := by ext p; simp [hD]
    rw [eqD]
    apply implication
    · exact measurable_divergence _ fun n => (meas_expectation D n).comp measurable_fst
    · exact measurable_limit _ _ (fun n => ((meas_count D n).comp measurable_snd).div
          ((meas_expectation D n).comp measurable_fst)) measurable_const
  · simp [hD]

theorem meas_value : Measurable (fun p : Par => cantorSeriesValue p.1 p.2) := by
  unfold cantorSeriesValue
  apply Measurable.tsum
  intro n
  exact ((coordinate n).comp measurable_snd).div ((meas_prefix (n+1)).comp measurable_fst)

end CantorBorel
