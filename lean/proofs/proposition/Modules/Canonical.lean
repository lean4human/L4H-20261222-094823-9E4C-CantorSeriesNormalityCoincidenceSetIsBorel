import ConvergenceStats

open Filter Topology

namespace CantorBorel

theorem digit_term_maximal (q x : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ)
    (h : x n + 1 = q n) :
    digitTerm q x n = 1 / cantorPrefixProduct q n - 1 / cantorPrefixProduct q (n+1) := by
  have hp := prefix_positive q basic n
  have hq : (0:ℝ) < q n := by exact_mod_cast (by have := basic n; omega : 0 < q n)
  have he : (x n : ℝ) + 1 = q n := by exact_mod_cast h
  unfold digitTerm clamp
  rw [min_eq_right (by omega)]
  rw [show cantorPrefixProduct q (n+1) = cantorPrefixProduct q n * (q n : ℝ) by
    simp [cantorPrefixProduct,Finset.prod_range_succ]]
  field_simp
  linarith

theorem maximal_prefix (q x : Seq) (basic : ∀ n, 2 ≤ q n) (h : ∀ n, x n + 1 = q n) (n : ℕ) :
    (∑ i ∈ Finset.range n, digitTerm q x i) = 1 - 1/cantorPrefixProduct q n := by
  induction n with
  | zero => simp [cantorPrefixProduct]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,digit_term_maximal q x basic n (h n)]
    ring

theorem maximal_tail (q x : Seq) (basic : ∀ n, 2 ≤ q n) (j : ℕ)
    (h : ∀ n ≥ j, x n + 1 = q n) :
    tailValue q x j = 1 := by
  have hb (i : ℕ) : 2 ≤ shiftSeq q j i := basic (j+i)
  have hm (i : ℕ) : shiftSeq x j i + 1 = shiftSeq q j i := h (j+i) (by omega)
  have hl : Tendsto (fun n => (1:ℝ)/cantorPrefixProduct (shiftSeq q j) n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (1:ℝ)/2^n) atTop (𝓝 0) := by
      simp_rw [← one_div_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun n => one_div_nonneg.mpr (prefix_positive _ hb n).le)
      (fun n => one_div_le_one_div_of_le (by positivity) (prefix_ge _ hb n)) hh
  have hfinite := (digit_summable (shiftSeq q j) (shiftSeq x j) hb).hasSum.tendsto_sum_nat
  simp_rw [maximal_prefix _ _ hb hm] at hfinite
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  have eq := tendsto_nhds_unique hfinite ht
  simpa [tail_as_sum] using eq

theorem invalid_eventually_maximal (q x : Seq) (hx : legal q x)
    (h : ¬ IsCantorDigitSequence q x) :
    ∃ N : ℕ, ∀ n ≥ N, x n + 1 = q n := by
  classical
  unfold IsCantorDigitSequence at h
  have hm : ¬ ∀ N, ∃ n, N ≤ n ∧ x n+1 ≠ q n := fun hn => h ⟨hx,hn⟩
  push Not at hm
  exact hm

theorem maximal_not_tailNormal (q x : Seq) (basic : ∀ n, 2 ≤ q n) (N : ℕ)
    (h : ∀ n ≥ N, x n + 1 = q n) :
    ¬ TailNormal q x := by
  intro hn
  let b : unitRationals := ⟨1,by norm_num,le_rfl⟩
  have hc := (stat_normalized _ _ (hinge_diverge (b.val:ℝ) q)).mp (hn b)
  have hb : (b.val:ℝ) = 1 := by norm_num [b]
  rw [hb] at hc
  change Tendsto (fun n => (∑ j ∈ Finset.range n, hinge 1 (tailValue q x (j+1))) / (n:ℝ))
    atTop (𝓝 (1^2/2)) at hc
  have hz (j : ℕ) (hj : N ≤ j) : hinge 1 (tailValue q x (j+1)) = 0 := by
    rw [maximal_tail q x basic (j+1) (fun k hk => h k (by omega))]
    simp [hinge]
  have hsum (n : ℕ) (hh : N ≤ n) :
      (∑ j ∈ Finset.range n, hinge 1 (tailValue q x (j+1))) =
      ∑ j ∈ Finset.range N, hinge 1 (tailValue q x (j+1)) := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hh)
    intro j _ hj
    exact hz j (by simpa using hj)
  have heq : (fun n => (∑ j ∈ Finset.range n, hinge 1 (tailValue q x (j+1))) / (n:ℝ)) =ᶠ[atTop]
      fun n => (∑ j ∈ Finset.range N, hinge 1 (tailValue q x (j+1))) / (n:ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hj
    rw [hsum n hj]
  have ht : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range N, hinge 1 (tailValue q x (j+1))) / (n:ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have no := tendsto_nhds_unique (hc.congr' heq) ht
  norm_num at no

theorem maximal_normal_summable (q x : Seq) (basic : ∀ n, 2 ≤ q n) (M : ℕ)
    (h : ∀ n ≥ M, x n + 1 = q n) (hn : IsCantorNormal q x) :
    Summable (fun n => 1 / (q n : ℝ)) := by
  classical
  by_contra hns
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by positivity)).mp hns
  have he (n : ℕ) : cantorBlockExpectation q [0] n = ∑ j ∈ Finset.range n, 1 / (q j:ℝ) := by
    unfold cantorBlockExpectation
    apply Finset.sum_congr rfl
    intro j _
    have hq : 0 < q j := by have := basic j; omega
    simp [hq]
  have hd' : Tendsto (cantorBlockExpectation q [0]) atTop atTop := by
    change Tendsto (fun n => cantorBlockExpectation q [0] n) atTop atTop
    simp_rw [he]
    exact hd
  have ht := hn [0] (by simp) hd'
  have count (n : ℕ) : cantorBlockCount x [0] n ≤ M := by
    unfold cantorBlockCount
    have sub : ((Finset.range n).filter (fun j => ∀ i : Fin ([0] : List ℕ).length,
        x (j + i) = ([0] : List ℕ).get i)) ⊆ Finset.range M := by
      intro j hj
      have hjz : x j = 0 := by
        have hh := (Finset.mem_filter.mp hj).2 ⟨0,by simp⟩
        simpa using hh
      apply Finset.mem_range.mpr
      by_contra hc
      have hh := h j (by omega)
      have := basic j
      omega
    exact (Finset.card_le_card sub).trans_eq (Finset.card_range _)
  have high := tendsto_atTop.mp hd' (2*(M:ℝ)+1)
  have near : ∀ᶠ n : ℕ in atTop, (1/2:ℝ) <
      (cantorBlockCount x [0] n : ℝ) / cantorBlockExpectation q [0] n :=
    ht.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n,ha,hb⟩ := (high.and near).exists
  have hp : 0 < cantorBlockExpectation q [0] n := by linarith
  rw [lt_div_iff₀ hp] at hb
  have hcount : (cantorBlockCount x [0] n : ℝ) ≤ M := by exact_mod_cast count n
  linarith

end CantorBorel
