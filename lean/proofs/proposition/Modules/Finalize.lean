import Application
import Canonical

open Filter Topology MeasureTheory

namespace CantorBorel

theorem coincidence_iff (q : Seq) (basic : ∀ n, 2 ≤ q n) :
    q ∈ normalityCoincidenceSet ↔ q ∉ extendedFailure := by
  classical
  constructor
  · intro h ⟨_,x,hx,hf⟩
    by_cases hc : IsCantorDigitSequence q x
    · exact hf ((h.2 x hc).trans (tailNormal_iff q x basic hc).symm)
    · obtain ⟨N,hN⟩ := invalid_eventually_maximal q x hx hc
      have ht := maximal_not_tailNormal q x basic N hN
      have hn : IsCantorNormal q x := by tauto
      exact excludes_summable basic (maximal_normal_summable q x basic N hN hn) h
  · intro h
    refine ⟨basic,fun x hx => ?_⟩
    by_contra hf
    exact h ⟨basic,x,hx.1,fun hh => hf (hh.trans (tailNormal_iff q x basic hx))⟩

theorem coincidence_eq :
    normalityCoincidenceSet = {q : Seq | ∀ n, 2 ≤ q n} ∩ extendedFailureᶜ := by
  ext q
  constructor
  · intro h
    exact ⟨h.1,(coincidence_iff q h.1).mp h⟩
  · rintro ⟨hq,hn⟩
    exact (coincidence_iff q hq).mpr hn

end CantorBorel
