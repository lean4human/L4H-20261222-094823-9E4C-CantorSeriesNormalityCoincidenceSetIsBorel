import ConvergenceStats

open Filter Topology MeasureTheory

namespace CantorBorel

theorem normal_not_tail_borel (b : unitRationals) :
    MeasurableSet {q : Seq | (∀ n, 2 ≤ q n) ∧
      ∃ x : Seq, legal q x ∧ IsCantorNormal q x ∧ ¬ (hingeStat (b.val:ℝ) q).converges x} := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (List ℕ)
  let s (q : Seq) (i : ℕ) := blockStat q (f i)
  let active (q : Seq) (i : ℕ) := blockActive q (f i)
  have eq (q x : Seq) : IsCantorNormal q x ↔ ∀ i, active q i → (s q i).converges x := by
    rw [normal_iff_stats]
    constructor
    · intro h i; exact h (f i)
    · intro h D
      obtain ⟨i,rfl⟩ := hf D
      exact h i
  have hb : (b.val:ℝ) ≤ 1 := by exact_mod_cast b.prop.2
  have h := failure_borel s active (fun q => hingeStat (b.val:ℝ) q) (fun _ => True)
    (fun q _ i => block_local q (f i))
    (fun q hq => hinge_local _ hb q hq)
    (fun q _ i n => block_cont q (f i) n)
    (fun q hq n => hinge_cont _ q hq n)
    (fun q i hi => hi.2)
    (fun q _ => hinge_diverge _ q)
    (fun i => block_active_meas (f i))
    (by simp)
    (fun i w n => block_error_meas (f i) (fromWord w) n)
    (fun i n => block_weight_meas (f i) n)
    (fun w n => hinge_error_meas _ (fromWord w) n)
    (fun n => hinge_weight_meas _ n)
  simpa only [eq, true_and] using h

theorem tail_not_block_borel (D : List ℕ) :
    MeasurableSet {q : Seq | (∀ n, 2 ≤ q n) ∧ blockActive q D ∧
      ∃ x : Seq, legal q x ∧ TailNormal q x ∧ ¬ (blockStat q D).converges x} := by
  obtain ⟨f,hf⟩ := exists_surjective_nat unitRationals
  let s (q : Seq) (i : ℕ) := hingeStat ((f i).val:ℝ) q
  have eq (q x : Seq) : TailNormal q x ↔ ∀ i, (s q i).converges x := by
    unfold TailNormal
    constructor
    · intro h i; exact h (f i)
    · intro h b
      obtain ⟨i,rfl⟩ := hf b
      exact h i
  have hb (i : ℕ) : ((f i).val:ℝ) ≤ 1 := by exact_mod_cast (f i).prop.2
  have h := failure_borel s (fun _ _ => True) (fun q => blockStat q D) (fun q => blockActive q D)
    (fun q hq i => hinge_local _ (hb i) q hq)
    (fun q _ => block_local q D)
    (fun q hq i n => hinge_cont _ q hq n)
    (fun q _ n => block_cont q D n)
    (fun q i _ => hinge_diverge ((f i).val:ℝ) q)
    (fun q hi => hi.2)
    (fun _ => by simp)
    (block_active_meas D)
    (fun i w n => hinge_error_meas ((f i).val:ℝ) (fromWord w) n)
    (fun i n => hinge_weight_meas ((f i).val:ℝ) n)
    (fun w n => block_error_meas D (fromWord w) n)
    (fun n => block_weight_meas D n)
  simpa only [eq, true_implies] using h

def extendedFailure : Set Seq :=
  {q | (∀ n, 2 ≤ q n) ∧ ∃ x : Seq, legal q x ∧ ¬ (IsCantorNormal q x ↔ TailNormal q x)}

theorem extended_failure_borel : MeasurableSet extendedFailure := by
  classical
  have eq : extendedFailure =
      (⋃ b : unitRationals, {q : Seq | (∀ n, 2 ≤ q n) ∧
        ∃ x : Seq, legal q x ∧ IsCantorNormal q x ∧ ¬ (hingeStat (b.val:ℝ) q).converges x}) ∪
      (⋃ D : List ℕ, {q : Seq | (∀ n, 2 ≤ q n) ∧ blockActive q D ∧
        ∃ x : Seq, legal q x ∧ TailNormal q x ∧ ¬ (blockStat q D).converges x}) := by
    ext q
    simp only [extendedFailure, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hq,x,hx,h⟩
      by_cases hn : IsCantorNormal q x
      · left
        have ht : ¬ TailNormal q x := fun ht => h (iff_of_true hn ht)
        unfold TailNormal at ht
        push Not at ht
        obtain ⟨b,hb⟩ := ht
        exact ⟨b,hq,x,hx,hn,hb⟩
      · right
        have ht : TailNormal q x := by tauto
        rw [normal_iff_stats] at hn
        push Not at hn
        obtain ⟨D,ha,hD⟩ := hn
        exact ⟨D,hq,ha,x,hx,ht,hD⟩
    · rintro (⟨b,hq,x,hx,hn,hb⟩ | ⟨D,hq,ha,x,hx,ht,hD⟩)
      · exact ⟨hq,x,hx,fun h => hb ((h.mp hn) b)⟩
      · exact ⟨hq,x,hx,fun h => hD ((normal_iff_stats _ _).mp (h.mpr ht) D ha)⟩
  rw [eq]
  exact (MeasurableSet.iUnion normal_not_tail_borel).union (MeasurableSet.iUnion tail_not_block_borel)

end CantorBorel
