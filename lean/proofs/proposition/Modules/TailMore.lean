import Tail

open Filter Topology

namespace CantorBorel

theorem tail_continuous (q : Seq) (basic : ∀ n, 2 ≤ q n) (j : ℕ) :
    Continuous (fun x => tailValue q x j) := by
  simp_rw [tail_as_sum]
  apply continuous_tsum (u := fun n => (1/2:ℝ)^n)
  · intro n
    unfold digitTerm clamp shiftSeq
    have hn : Continuous (fun k : ℕ => ((min (q (j+n)-1) k : ℕ) : ℝ)) :=
      continuous_of_discreteTopology
    exact (hn.comp (continuous_apply (A := fun _ : ℕ => ℕ) (j+n))).div_const _
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro n x
    have h := digit_bound (shiftSeq q j) (shiftSeq x j) (fun k => basic (j+k)) n
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact digit_le_geom _ _ (fun k => basic (j+k)) n

theorem tail_meas (x : Seq) (j : ℕ) : Measurable (fun q : Seq => tailValue q x j) := by
  simp_rw [tail_as_sum]
  apply Measurable.tsum
  intro n
  unfold digitTerm clamp shiftSeq
  have mf : Measurable (fun q : Seq => ((min (q (j+n)-1) (x (j+n)) : ℕ) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => ((min (k-1) (x (j+n)) : ℕ) : ℝ))).comp
      (continuous_apply _).measurable
  have ms : Measurable (fun q : Seq => shiftSeq q j) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (continuous_apply _).measurable
  exact mf.div ((meas_prefix (n+1)).comp ms)

theorem clamp_eq (q x : Seq) (hx : legal q x) : clamp q x = x := by
  funext n
  exact min_eq_right (by have := hx n; omega)

theorem tail_lt_one (q x : Seq) (basic : ∀ n, 2 ≤ q n)
    (hx : IsCantorDigitSequence q x) (j : ℕ) : tailValue q x j < 1 := by
  obtain ⟨k,hjk,hk⟩ := hx.2 j
  have hxk := hx.1 k
  let l := k-j
  have hl : j+l = k := by dsimp [l]; omega
  have shift_basic (n : ℕ) : 2 ≤ shiftSeq q j n := basic (j+n)
  have hq : (0:ℝ) < q k := by exact_mod_cast (by have := basic k; omega : 0 < q k)
  have hd : (clamp (shiftSeq q j) (shiftSeq x j) l : ℝ) < (q k : ℝ) - 1 := by
    have hh : x k < q k - 1 := by omega
    have hk' : (x k : ℝ) < (q k : ℝ)-1 := by
      have hc : ((q k - 1 : ℕ) : ℝ) = (q k : ℝ)-1 := by
        simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ q k by have := basic k; omega))
      rw [← hc]
      exact_mod_cast hh
    simpa [shiftSeq,clamp,hl,min_eq_right (by omega : x k ≤ q k-1)] using hk'
  have hPrefix : cantorPrefixProduct (shiftSeq q j) (l+1) =
      cantorPrefixProduct (shiftSeq q j) l * (q k : ℝ) := by
    simp [cantorPrefixProduct,Finset.prod_range_succ,shiftSeq,hl]
  have term : digitTerm (shiftSeq q j) (shiftSeq x j) l <
      1/cantorPrefixProduct (shiftSeq q j) l - 1/cantorPrefixProduct (shiftSeq q j) (l+1) := by
    unfold digitTerm
    rw [hPrefix]
    have hp := prefix_positive _ shift_basic l
    have eq : 1 / cantorPrefixProduct (shiftSeq q j) l -
        1 / (cantorPrefixProduct (shiftSeq q j) l * (q k : ℝ)) =
        ((q k : ℝ)-1) / (cantorPrefixProduct (shiftSeq q j) l * (q k : ℝ)) := by
      field_simp
    rw [eq]
    exact div_lt_div_of_pos_right hd (mul_pos hp hq)
  rw [tail_split q x basic j (l+1),Finset.sum_range_succ]
  have tailB := (tail_range q x basic (j+(l+1))).2
  have bound := div_le_div_of_nonneg_right tailB
    (prefix_positive _ shift_basic (l+1)).le
  linarith [finite_sum_bound (shiftSeq q j) (shiftSeq x j) shift_basic l]

theorem tail_orbit (q x : Seq) (basic : ∀ n, 2 ≤ q n)
    (hx : IsCantorDigitSequence q x) (j : ℕ) :
    Int.fract (cantorPrefixProduct q j * cantorSeriesValue q x) = tailValue q x j := by
  have cl := clamp_eq q x hx.1
  have zeroShift (q : Seq) : shiftSeq q 0 = q := by funext n; simp [shiftSeq]
  have hzero : tailValue q x 0 = cantorSeriesValue q x := by rw [tailValue,cl,zeroShift,zeroShift]
  have hp := prefix_positive q basic j
  rw [← hzero,tail_split q x basic 0 j,zero_add]
  have z (i : ℕ) (hi : i ∈ Finset.range j) :
      ∃ n : ℕ, cantorPrefixProduct q j *
          digitTerm (shiftSeq q 0) (shiftSeq x 0) i = n := by
    let r := j-(i+1)
    have hh : i+1+r=j := by have := Finset.mem_range.mp hi; dsimp [r]; omega
    let n := x i * ∏ a ∈ Finset.range r, q (i+1+a)
    refine ⟨n,?_⟩
    unfold digitTerm clamp shiftSeq n
    simp only [zero_add]
    rw [min_eq_right (by have := hx.1 i; omega),← hh,prefix_split]
    have hpos := prefix_positive q basic (i+1)
    rw [show (fun n => q n) = q by rfl]
    push_cast
    change cantorPrefixProduct q (i+1) * cantorPrefixProduct (shiftSeq q (i+1)) r *
      ((x i : ℝ) / cantorPrefixProduct q (i+1)) = _
    rw [show (∏ a ∈ Finset.range r, (q (i+1+a) : ℝ)) =
      cantorPrefixProduct (shiftSeq q (i+1)) r by rfl]
    field_simp
  have total : ∃ n : ℕ, (∑ i ∈ Finset.range j, cantorPrefixProduct q j *
        digitTerm (shiftSeq q 0) (shiftSeq x 0) i) = n := by
    classical
    choose f hf using z
    refine ⟨∑ i : Fin j, f i.val (Finset.mem_range.mpr i.isLt),?_⟩
    rw [Nat.cast_sum,Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    simpa only [hlt,dite_eq_left] using hf i hi
  rw [mul_add,Finset.mul_sum]
  obtain ⟨n,hn⟩ := total
  rw [hn]
  have hshift : shiftSeq q 0 = q := by funext i; simp [shiftSeq]
  rw [hshift]
  have cancel : cantorPrefixProduct q j * (tailValue q x j / cantorPrefixProduct q j) =
      tailValue q x j := by field_simp
  rw [cancel,add_comm,Int.fract_add_natCast,Int.fract_eq_self]
  exact ⟨(tail_range q x basic j).1, tail_lt_one q x basic hx j⟩

end CantorBorel
