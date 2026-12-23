import BlockStat

open Filter Topology

namespace CantorBorel

def shiftSeq (q : Seq) (j : ℕ) : Seq := fun n => q (j+n)

def clamp (q x : Seq) (n : ℕ) : ℕ := min (q n - 1) (x n)

noncomputable def tailValue (q x : Seq) (j : ℕ) : ℝ :=
  cantorSeriesValue (shiftSeq q j) (shiftSeq (clamp q x) j)

theorem prefix_ge (q : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    (2:ℝ)^n ≤ cantorPrefixProduct q n := by
  induction n with
  | zero => simp [cantorPrefixProduct]
  | succ n ih =>
    unfold cantorPrefixProduct at *
    rw [pow_succ,Finset.prod_range_succ]
    have hq : (2:ℝ) ≤ q n := by exact_mod_cast basic n
    exact mul_le_mul ih hq (by norm_num) (by positivity)

theorem prefix_positive (q : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    0 < cantorPrefixProduct q n := (by positivity : (0:ℝ) < 2^n).trans_le (prefix_ge q basic n)

theorem prefix_split (q : Seq) (j n : ℕ) :
    cantorPrefixProduct q (j+n) = cantorPrefixProduct q j * cantorPrefixProduct (shiftSeq q j) n := by
  induction n with
  | zero => simp [cantorPrefixProduct]
  | succ n ih =>
    change cantorPrefixProduct q ((j+n)+1) = _
    unfold cantorPrefixProduct at *
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    simp [shiftSeq,mul_assoc]

noncomputable def digitTerm (q x : Seq) (n : ℕ) : ℝ :=
  (clamp q x n : ℝ) / cantorPrefixProduct q (n+1)

theorem digit_bound (q x : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    0 ≤ digitTerm q x n ∧
    digitTerm q x n ≤ 1 / cantorPrefixProduct q n - 1 / cantorPrefixProduct q (n+1) := by
  have hp := prefix_positive q basic n
  have hp' := prefix_positive q basic (n+1)
  have hq : (0:ℝ) < q n := by exact_mod_cast (by have := basic n; omega : 0 < q n)
  have hcl : (clamp q x n : ℝ) ≤ (q n : ℝ) - 1 := by
    unfold clamp
    have h := min_le_left (q n-1) (x n)
    have hs : (↑(q n - 1) : ℝ) = (q n : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ q n by have := basic n; omega))
    exact (Nat.cast_le.mpr h).trans_eq hs
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hp'.le
  · unfold digitTerm
    rw [show cantorPrefixProduct q (n+1) = cantorPrefixProduct q n * (q n : ℝ) by
      simp [cantorPrefixProduct,Finset.prod_range_succ]]
    have eq : 1 / cantorPrefixProduct q n - 1 / (cantorPrefixProduct q n * (q n : ℝ)) =
        ((q n : ℝ)-1) / (cantorPrefixProduct q n * (q n : ℝ)) := by field_simp
    rw [eq]
    exact div_le_div_of_nonneg_right hcl (mul_nonneg hp.le hq.le)

theorem finite_sum_bound (q x : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    (∑ i ∈ Finset.range n, digitTerm q x i) ≤ 1 - 1/cantorPrefixProduct q n := by
  induction n with
  | zero => simp [cantorPrefixProduct]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [(digit_bound q x basic n).2]

theorem digit_le_geom (q x : Seq) (basic : ∀ n, 2 ≤ q n) (n : ℕ) :
    digitTerm q x n ≤ (1/2:ℝ)^n := by
  have h := (digit_bound q x basic n).2
  have hp := prefix_positive q basic (n+1)
  have hp0 := prefix_ge q basic n
  have hrec := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^n) hp0
  rw [one_div_pow] at *
  linarith [one_div_nonneg.mpr hp.le]

theorem digit_summable (q x : Seq) (basic : ∀ n, 2 ≤ q n) :
    Summable (digitTerm q x) :=
  Summable.of_nonneg_of_le (fun n => (digit_bound q x basic n).1)
    (digit_le_geom q x basic)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem sum_unit_bound (q x : Seq) (basic : ∀ n, 2 ≤ q n) :
    0 ≤ ∑' n, digitTerm q x n ∧ (∑' n, digitTerm q x n) ≤ 1 := by
  refine ⟨tsum_nonneg fun n => (digit_bound q x basic n).1,?_⟩
  apply le_of_tendsto (digit_summable q x basic).hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n =>
    (finite_sum_bound q x basic n).trans (by have := one_div_nonneg.mpr (prefix_positive q basic n).le; linarith)

theorem tail_as_sum (q x : Seq) (j : ℕ) :
    tailValue q x j = ∑' n, digitTerm (shiftSeq q j) (shiftSeq x j) n := rfl

theorem tail_range (q x : Seq) (basic : ∀ n, 2 ≤ q n) (j : ℕ) :
    0 ≤ tailValue q x j ∧ tailValue q x j ≤ 1 :=
  sum_unit_bound _ _ (fun n => basic (j+n))

theorem tail_split (q x : Seq) (basic : ∀ n, 2 ≤ q n) (j m : ℕ) :
    tailValue q x j =
      (∑ i ∈ Finset.range m, digitTerm (shiftSeq q j) (shiftSeq x j) i) +
      tailValue q x (j+m) / cantorPrefixProduct (shiftSeq q j) m := by
  have hs := digit_summable (shiftSeq q j) (shiftSeq x j) (fun n => basic (j+n))
  rw [tail_as_sum, ← hs.sum_add_tsum_nat_add m]
  congr 1
  rw [tail_as_sum, div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr
  intro n
  unfold digitTerm
  rw [show n+m+1 = m+(n+1) by omega,prefix_split]
  have shift (a : Seq) : shiftSeq (shiftSeq a j) m = shiftSeq a (j+m) := by
    funext k
    simp [shiftSeq, Nat.add_assoc]
  rw [shift q]
  have num : clamp (shiftSeq q j) (shiftSeq x j) (n + m) =
      clamp (shiftSeq q (j+m)) (shiftSeq x (j+m)) n := by
    simp [clamp,shiftSeq,Nat.add_assoc,Nat.add_comm n m]
  rw [num]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem tail_splice (q a b : Seq) (basic : ∀ n, 2 ≤ q n) (j m : ℕ) (h : j ≤ m) :
    |tailValue q (splice a b m) j - tailValue q a j| ≤ (1/2:ℝ)^(m-j) := by
  let l := m-j
  have hl : j+l = m := by dsimp [l]; omega
  have e (i : ℕ) (hi : i ∈ Finset.range l) :
      digitTerm (shiftSeq q j) (shiftSeq (splice a b m) j) i =
      digitTerm (shiftSeq q j) (shiftSeq a j) i := by
    unfold digitTerm clamp shiftSeq
    have hi' := Finset.mem_range.mp hi
    simp [splice,show j+i < m by omega]
  rw [tail_split q (splice a b m) basic j l, tail_split q a basic j l,hl]
  rw [Finset.sum_congr rfl e]
  let P := cantorPrefixProduct (shiftSeq q j) l
  have ppos : 0 < P := prefix_positive _ (fun n => basic (j+n)) l
  have e' : ((∑ i ∈ Finset.range l, digitTerm (shiftSeq q j) (shiftSeq a j) i) +
      tailValue q (splice a b m) m / P -
      ((∑ i ∈ Finset.range l, digitTerm (shiftSeq q j) (shiftSeq a j) i) +
      tailValue q a m / P)) =
      (tailValue q (splice a b m) m - tailValue q a m) / P := by ring
  change |((∑ i ∈ Finset.range l, digitTerm (shiftSeq q j) (shiftSeq a j) i) + _ / P -
      ((∑ i ∈ Finset.range l, digitTerm (shiftSeq q j) (shiftSeq a j) i) + _ / P))| ≤ _
  rw [e',abs_div,abs_of_pos ppos]
  have hA := tail_range q a basic m
  have hB := tail_range q (splice a b m) basic m
  have diff : |tailValue q (splice a b m) m - tailValue q a m| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  apply (div_le_div_of_nonneg_right diff ppos.le).trans
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (prefix_ge _ (fun n => basic (j+n)) l)

theorem tail_after_cut (q a b : Seq) (j m : ℕ) (h : m ≤ j) :
    tailValue q (splice a b m) j = tailValue q b j := by
  unfold tailValue cantorSeriesValue
  apply tsum_congr
  intro n
  simp [shiftSeq,clamp,splice,show ¬ j+n < m by omega]

end CantorBorel
