import SearchBorel

open Filter Topology MeasureTheory

namespace CantorBorel

theorem allCountable {α : Type*} [MeasurableSpace α] {ι : Type*} [Countable ι] (P : ι → α → Prop)
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∀ i, P i a} := by
  have eq : {a | ∀ i, P i a} = ⋂ i, {a | P i a} := by ext; simp
  rw [eq]
  exact MeasurableSet.iInter h

theorem someCountable {α : Type*} [MeasurableSpace α] {ι : Type*} [Countable ι] (P : ι → α → Prop)
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∃ i, P i a} := by
  have eq : {a | ∃ i, P i a} = ⋃ i, {a | P i a} := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion h

theorem legal_word_borel (w : List ℕ) : MeasurableSet {q : Seq | legal q (fromWord w)} := by
  unfold legal
  exact allNat _ fun n => measurableSet_lt measurable_const (continuous_apply n).measurable

theorem finiteTests_borel (s : Seq → ℕ → Stat) (active : Seq → ℕ → Prop)
    (bad : Seq → Stat) (ε : ℝ)
    (activeM : ∀ i, MeasurableSet {q | active q i})
    (errM : ∀ i w n, Measurable (fun q => (s q i).error (fromWord w) n))
    (weightM : ∀ i n, Measurable (fun q => (s q i).weight n))
    (badErrM : ∀ w n, Measurable (fun q => (bad q).error (fromWord w) n))
    (badWeightM : ∀ n, Measurable (fun q => (bad q).weight n)) :
    MeasurableSet {q | FiniteTests q (s q) (active q) (bad q) ε} := by
  unfold FiniteTests
  apply allNat
  intro k
  apply someNat
  intro T
  apply allNat
  intro L
  apply someNat
  intro N
  apply someCountable
  intro w
  by_cases hl : L ≤ N ∧ T ≤ N
  · have eq :
      {q | L ≤ N ∧ T ≤ N ∧ legal q (fromWord w) ∧
        (∀ n, T ≤ n → n ≤ N → ∀ i < k, active q i →
            |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n) ∧
        ε * (bad q).weight N < |(bad q).error (fromWord w) N|} =
      {q | legal q (fromWord w)} ∩
      ({q | ∀ n, T ≤ n → n ≤ N → ∀ i < k, active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} ∩
      {q | ε * (bad q).weight N < |(bad q).error (fromWord w) N|}) := by ext q; simp [hl.1,hl.2]
    rw [eq]
    refine (legal_word_borel w).inter (MeasurableSet.inter ?_ ?_)
    · apply allNat
      intro n
      by_cases hn : T ≤ n ∧ n ≤ N
      · have eq' : {q | T ≤ n → n ≤ N → ∀ i < k, active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} =
          {q | ∀ i < k, active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} := by ext; simp [hn.1,hn.2]
        rw [eq']
        apply allNat
        intro i
        by_cases hi : i < k
        · have eq'' : {q | i < k → active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} =
          {q | active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} := by ext; simp [hi]
          rw [eq'']
          exact implication (activeM i) (measurableSet_lt ((errM i w n).abs)
            (measurable_const.mul (weightM i n)))
        · have eq'' : {q | i < k → active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} = Set.univ := by ext; simp [hi]
          rw [eq'']; exact MeasurableSet.univ
      · have eq' : {q | T ≤ n → n ≤ N → ∀ i < k, active q i →
          |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n} = Set.univ := by
          ext q; simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]; tauto
        rw [eq']; exact MeasurableSet.univ
    · exact measurableSet_lt (measurable_const.mul (badWeightM N)) (badErrM w N).abs
  · have eq :
      {q | L ≤ N ∧ T ≤ N ∧ legal q (fromWord w) ∧
        (∀ n, T ≤ n → n ≤ N → ∀ i < k, active q i →
            |(s q i).error (fromWord w) n| < tolerance k * (s q i).weight n) ∧
        ε * (bad q).weight N < |(bad q).error (fromWord w) N|} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [eq]; exact MeasurableSet.empty

/-- Existence of a stream satisfying one convergence family and failing one
divergent statistic of another family is Borel on the basic sequence space. -/
theorem failure_borel (s : Seq → ℕ → Stat) (active : Seq → ℕ → Prop)
    (bad : Seq → Stat) (badActive : Seq → Prop)
    (valid : ∀ q, (∀ n, 2 ≤ q n) → ∀ i, (s q i).local q)
    (badValid : ∀ q, (∀ n, 2 ≤ q n) → (bad q).local q)
    (cont : ∀ q, (∀ n, 2 ≤ q n) → ∀ i n, Continuous (fun x => (s q i).value x n))
    (badCont : ∀ q, (∀ n, 2 ≤ q n) → ∀ n, Continuous (fun x => (bad q).value x n))
    (diverge : ∀ q i, active q i → Tendsto (s q i).weight atTop atTop)
    (badDiverge : ∀ q, badActive q → Tendsto (bad q).weight atTop atTop)
    (activeM : ∀ i, MeasurableSet {q | active q i})
    (badActiveM : MeasurableSet {q | badActive q})
    (errM : ∀ i w n, Measurable (fun q => (s q i).error (fromWord w) n))
    (weightM : ∀ i n, Measurable (fun q => (s q i).weight n))
    (badErrM : ∀ w n, Measurable (fun q => (bad q).error (fromWord w) n))
    (badWeightM : ∀ n, Measurable (fun q => (bad q).weight n)) :
    MeasurableSet {q | (∀ n, 2 ≤ q n) ∧ badActive q ∧
      ∃ x : Seq, legal q x ∧ (∀ i, active q i → (s q i).converges x) ∧ ¬ (bad q).converges x} := by
  have eq :
      {q | (∀ n, 2 ≤ q n) ∧ badActive q ∧
        ∃ x : Seq, legal q x ∧ (∀ i, active q i → (s q i).converges x) ∧ ¬ (bad q).converges x} =
      {q | ∀ n, 2 ≤ q n} ∩ ({q | badActive q} ∩
      {q | ∃ ε : ℚ, 0 < ε ∧ FiniteTests q (s q) (active q) (bad q) ε}) := by
    ext q
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
    refine and_congr_right fun hq => and_congr_right fun hb => ⟨?_,?_⟩
    · rintro ⟨x,hx,hs,hbad⟩
      exact witness_to_finite hq (cont q hq) (badCont q hq) (diverge q) (badDiverge q hb)
        x hx hs hbad
    · rintro ⟨ε,hε,htest⟩
      obtain ⟨T,hT⟩ := finite_to_prefix htest
      exact prefix_witness (valid q hq) (badValid q hq) (diverge q) (badDiverge q hb)
        (by exact_mod_cast hε) T hT
  rw [eq]
  refine basic_closed.measurableSet.inter (badActiveM.inter ?_)
  apply someCountable
  intro ε
  by_cases hε : 0 < ε
  · have eq' : {q | 0 < ε ∧ FiniteTests q (s q) (active q) (bad q) ε} =
      {q | FiniteTests q (s q) (active q) (bad q) ε} := by ext; simp [hε]
    rw [eq']
    exact finiteTests_borel s active bad _ activeM errM weightM badErrM badWeightM
  · have eq' : {q | 0 < ε ∧ FiniteTests q (s q) (active q) (bad q) ε} = ∅ := by ext; simp [hε]
    rw [eq']; exact MeasurableSet.empty

end CantorBorel
