import Glue

open Filter Topology

namespace CantorBorel

noncomputable def blockTerm (D : List ℕ) (x : Seq) (j : ℕ) : ℝ :=
  if ∀ i : Fin D.length, x (j+i) = D.get i then 1 else 0

theorem blockTerm_range (D : List ℕ) (x : Seq) (j : ℕ) :
    0 ≤ blockTerm D x j ∧ blockTerm D x j ≤ 1 := by
  unfold blockTerm
  split_ifs <;> norm_num

theorem block_count_sum (D : List ℕ) (x : Seq) (n : ℕ) :
    (cantorBlockCount x D n : ℝ) = ∑ j ∈ Finset.range n, blockTerm D x j := by
  rw [cantorBlockCount]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  unfold blockTerm
  split <;> norm_num

theorem block_prefix_eq (D : List ℕ) (a b : Seq) (m j : ℕ) (h : j+D.length ≤ m) :
    blockTerm D (splice a b m) j = blockTerm D a j := by
  unfold blockTerm
  have term (i : Fin D.length) : splice a b m (j+i) = a (j+i) := by
    have hi := i.isLt
    simp [splice, show j + (i:ℕ) < m by omega]
  simp_rw [term]

theorem block_suffix_eq (D : List ℕ) (a b : Seq) (m j : ℕ) (h : m ≤ j) :
    blockTerm D (splice a b m) j = blockTerm D b j := by
  unfold blockTerm
  have term (i : Fin D.length) : splice a b m (j+i) = b (j+i) := by
    simp [splice, show ¬ j + (i:ℕ) < m by omega]
  simp_rw [term]

theorem block_difference (D : List ℕ) (a b : Seq) (m n : ℕ) (h : n ≤ m) :
    |∑ j ∈ Finset.range n, (blockTerm D (splice a b m) j - blockTerm D a j)| ≤ D.length := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, |blockTerm D (splice a b m) j - blockTerm D a j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, if j+D.length ≤ m then (0:ℝ) else 1 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j+D.length ≤ m
      · simp [block_prefix_eq D a b m j hj,hj]
      · rw [ite_eq_right hj,abs_le]
        obtain ⟨h₁,h₂⟩ := blockTerm_range D (splice a b m) j
        obtain ⟨h₃,h₄⟩ := blockTerm_range D a j
        constructor <;> linarith
    _ ≤ D.length := by
      have eq : (∑ j ∈ Finset.range n, if j+D.length ≤ m then (0:ℝ) else 1) =
          (((Finset.range n).filter (fun j => m < j+D.length)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j + D.length ≤ m <;> simp [hj, Nat.lt_of_not_ge]
      rw [eq]
      have sub : (Finset.range n).filter (fun j => m < j+D.length) ⊆
          Finset.Ico (m+1-D.length) m := by
        intro j hj
        obtain ⟨hlt,hr⟩ := Finset.mem_filter.mp hj
        have hj' := Finset.mem_range.mp hlt
        simp [Finset.mem_Ico]
        omega
      have hc := Finset.card_le_card sub
      rw [Nat.card_Ico] at hc
      exact_mod_cast (hc.trans (by omega : m-(m+1-D.length) ≤ D.length))

noncomputable def blockStat (q : Seq) (D : List ℕ) : Stat where
  value x n := (cantorBlockCount x D n : ℝ)
  weight n := cantorBlockExpectation q D n
  center := 1
  envelope := 1
  errorBound := D.length
  bound_nonnegative := by positivity
  envelope_nonnegative := by norm_num
  weight_nonnegative n := by
    unfold cantorBlockExpectation
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity
  weight_monotone := by
    intro n m h
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    intro j hj hn
    split_ifs <;> positivity

theorem block_local (q : Seq) (D : List ℕ) : (blockStat q D).local q := by
  refine ⟨?_,?_,?_⟩
  · intro a ha n
    change |(cantorBlockCount a D n : ℝ)| ≤ 1 * n
    rw [abs_of_nonneg (by positivity),one_mul]
    exact_mod_cast (Finset.card_filter_le (s := Finset.range n) (p := fun j => ∀ i : Fin D.length, a (j+i) = D.get i)).trans_eq (Finset.card_range _)
  · intro a b ha hb m n h
    change |(cantorBlockCount (splice a b m) D n : ℝ) - cantorBlockCount a D n| ≤ D.length
    simp only [block_count_sum, ← Finset.sum_sub_distrib]
    exact block_difference D a b m n h
  · intro a b ha hb m n h
    have eq (x : Seq) : ∑ j ∈ Finset.range n, blockTerm D x j =
        (∑ j ∈ Finset.range m, blockTerm D x j) + ∑ j ∈ Finset.Ico m n, blockTerm D x j := by
      have disj : Disjoint (Finset.range m) (Finset.Ico m n) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact (Nat.not_lt.mpr (Finset.mem_Ico.mp hj).1) (Finset.mem_range.mp hi)
      have union : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
        ext i
        simp
        omega
      rw [← Finset.sum_union disj, union]
    change |(cantorBlockCount (splice a b m) D n : ℝ) - cantorBlockCount b D n -
        cantorBlockCount a D m + cantorBlockCount b D m| ≤ D.length
    simp only [block_count_sum]
    rw [eq (splice a b m),eq b]
    have htail : ∑ j ∈ Finset.Ico m n, blockTerm D (splice a b m) j =
        ∑ j ∈ Finset.Ico m n, blockTerm D b j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact block_suffix_eq D a b m j (Finset.mem_Ico.mp hj).1
    rw [htail]
    have e := block_difference D a b m m le_rfl
    rw [Finset.sum_sub_distrib] at e
    have ee : (∑ j ∈ Finset.range m, blockTerm D (splice a b m) j) +
          (∑ j ∈ Finset.Ico m n, blockTerm D b j) -
          ((∑ j ∈ Finset.range m, blockTerm D b j) + (∑ j ∈ Finset.Ico m n, blockTerm D b j)) -
          (∑ j ∈ Finset.range m, blockTerm D a j) + (∑ j ∈ Finset.range m, blockTerm D b j) =
          (∑ j ∈ Finset.range m, blockTerm D (splice a b m) j) -
          (∑ j ∈ Finset.range m, blockTerm D a j) := by ring
    rw [ee]
    exact e

theorem block_cont (q : Seq) (D : List ℕ) (n : ℕ) :
    Continuous (fun x => (blockStat q D).value x n) := by
  change Continuous (fun x => (cantorBlockCount x D n : ℝ))
  simp_rw [block_count_sum]
  apply continuous_finsetSum
  intro j _
  apply Continuous.if
  · have eq : {x : Seq | ∀ i : Fin D.length, x (j+i) = D.get i} =
        ⋂ i : Fin D.length, {x : Seq | x (j+i) = D.get i} := by ext x; simp
    rw [eq]
    have cl : IsClopen (⋂ i : Fin D.length, {x : Seq | x (j+i) = D.get i}) := by
      apply isClopen_iInter_of_finite
      intro i
      change IsClopen ((fun x : Seq => x (j+i)) ⁻¹' ({D.get i} : Set ℕ))
      exact (isClopen_discrete _).preimage (continuous_apply _)
    rw [cl.frontier_eq]
    simp
  · exact continuous_const
  · exact continuous_const

end CantorBorel
