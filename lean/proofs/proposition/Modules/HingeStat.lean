import TailMore

open Filter Topology

namespace CantorBorel

noncomputable def hinge (b t : ℝ) : ℝ := max 0 (b-t)

theorem hinge_lipschitz (b : ℝ) : LipschitzWith 1 (hinge b) := by
  have h : LipschitzWith 1 (fun t : ℝ => b-t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    have e : (b-x)-(b-y) = -(x-y) := by ring
    rw [e,abs_neg]
    simp
  exact h.const_max 0

theorem hinge_range {b t : ℝ} (hb : b ≤ 1) (ht : 0 ≤ t) :
    0 ≤ hinge b t ∧ hinge b t ≤ 1 := by
  unfold hinge
  exact ⟨le_max_left _ _,max_le zero_le_one (by linarith)⟩

theorem hinge_change (b t u : ℝ) : |hinge b t - hinge b u| ≤ |t-u| := by
  simpa [Real.dist_eq] using (hinge_lipschitz b).dist_le_mul t u

noncomputable def hingeTerm (b : ℝ) (q x : Seq) (j : ℕ) : ℝ :=
  hinge b (tailValue q x (j+1))

noncomputable def hingeStat (b : ℝ) (q : Seq) : Stat where
  value x n := ∑ j ∈ Finset.range n, hingeTerm b q x j
  weight n := n
  center := b^2/2
  errorBound := 2
  envelope := 1
  bound_nonnegative := by norm_num
  envelope_nonnegative := by norm_num
  weight_monotone := fun a b h => by show (a : ℝ) ≤ (b : ℝ); exact_mod_cast h
  weight_nonnegative := fun n => Nat.cast_nonneg n

theorem hinge_summand (b : ℝ) (q a c : Seq) (basic : ∀ n, 2 ≤ q n) (m j : ℕ)
    (hj : j < m) : |hingeTerm b q (splice a c m) j - hingeTerm b q a j| ≤
      (1/2:ℝ)^(m-(j+1)) :=
  (hinge_change b _ _).trans (tail_splice _ _ _ basic _ _ (by omega))

theorem hinge_prefix_difference (b : ℝ) (q a c : Seq) (basic : ∀ n, 2 ≤ q n) (m n : ℕ)
    (h : n ≤ m) :
    |∑ j ∈ Finset.range n, (hingeTerm b q (splice a c m) j - hingeTerm b q a j)| ≤ 2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, |hingeTerm b q (splice a c m) j - hingeTerm b q a j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, (1/2:ℝ)^(m-(j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hinge_summand _ _ _ _ basic _ _ ((Finset.mem_range.mp hj).trans_le h)
    _ ≤ ∑ j ∈ Finset.range m, (1/2:ℝ)^j := by
      apply Finset.sum_le_sum_of_injOn (fun j => m-(j+1))
      · intro i hi j hj he
        have hi' := (Finset.mem_range.mp hi).trans_le h
        have hj' := (Finset.mem_range.mp hj).trans_le h
        change m - (i+1) = m - (j+1) at he
        omega
      · intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        have h' := (Finset.mem_range.mp hj).trans_le h
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        exact le_rfl
      · intro i hi _
        positivity
    _ ≤ 2 := by
      have hs := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
      have hl := hs.sum_le_tsum (Finset.range m) (fun i _ => by positivity)
      have hgeo : (∑' j : ℕ, (1/2:ℝ)^j) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith

theorem hinge_local (b : ℝ) (hb : b ≤ 1) (q : Seq) (basic : ∀ n, 2 ≤ q n) :
    (hingeStat b q).local q := by
  refine ⟨?_,?_,?_⟩
  · intro x _ n
    change |∑ j ∈ Finset.range n, hingeTerm b q x j| ≤ 1 * n
    have h (i : ℕ) : 0 ≤ hingeTerm b q x i ∧ hingeTerm b q x i ≤ 1 :=
      hinge_range hb (tail_range q x basic (i+1)).1
    rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => (h j).1)),one_mul]
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => (h j).2)
  · intro a c _ _ m n h
    change |(∑ j ∈ Finset.range n, hingeTerm b q (splice a c m) j) -
      ∑ j ∈ Finset.range n, hingeTerm b q a j| ≤ 2
    rw [← Finset.sum_sub_distrib]
    exact hinge_prefix_difference b q a c basic m n h
  · intro a c _ _ m n h
    let f := hingeTerm b q (splice a c m)
    let g := hingeTerm b q c
    let o := hingeTerm b q a
    have sp (z : ℕ → ℝ) : ∑ j ∈ Finset.range n, z j =
        (∑ j ∈ Finset.range m, z j) + ∑ j ∈ Finset.Ico m n, z j := by
      have disj : Disjoint (Finset.range m) (Finset.Ico m n) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact (Nat.not_lt.mpr (Finset.mem_Ico.mp hj).1) (Finset.mem_range.mp hi)
      have union : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
        ext i
        simp
        omega
      rw [← Finset.sum_union disj,union]
    change |(∑ j ∈ Finset.range n,f j) - (∑ j ∈ Finset.range n,g j) -
      (∑ j ∈ Finset.range m,o j) + (∑ j ∈ Finset.range m,g j)| ≤ 2
    have same : ∑ j ∈ Finset.Ico m n, f j = ∑ j ∈ Finset.Ico m n, g j := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [f,g,hingeTerm]
      rw [tail_after_cut q a c (j+1) m ((Finset.mem_Ico.mp hj).1.trans j.le_succ)]
    rw [sp f,sp g,same]
    have hpre := hinge_prefix_difference b q a c basic m m le_rfl
    rw [Finset.sum_sub_distrib] at hpre
    change |(∑ j ∈ Finset.range m, f j) - (∑ j ∈ Finset.range m, o j)| ≤ 2 at hpre
    convert hpre using 2
    ring

theorem hinge_cont (b : ℝ) (q : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    Continuous (fun x => (hingeStat b q).value x n) := by
  change Continuous (fun x : Seq => ∑ j ∈ Finset.range n, hingeTerm b q x j)
  apply continuous_finsetSum
  intro j _
  exact (hinge_lipschitz b).continuous.comp (tail_continuous q basic (j+1))

theorem hinge_weight_meas (b : ℝ) (n : ℕ) : Measurable (fun q : Seq => (hingeStat b q).weight n) :=
  measurable_const

theorem hinge_error_meas (b : ℝ) (x : Seq) (n : ℕ) :
    Measurable (fun q : Seq => (hingeStat b q).error x n) := by
  change Measurable (fun q : Seq => (∑ j ∈ Finset.range n, hingeTerm b q x j) - b^2/2 * n)
  apply Measurable.sub _ measurable_const
  apply Finset.measurable_sum
  intro j _
  exact (hinge_lipschitz b).continuous.measurable.comp (tail_meas x (j+1))

theorem hinge_diverge (b : ℝ) (q : Seq) : Tendsto (hingeStat b q).weight atTop atTop :=
  tendsto_natCast_atTop_atTop

end CantorBorel
