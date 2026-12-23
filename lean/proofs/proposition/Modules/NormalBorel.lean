import Target

open Filter Topology

namespace CantorBorel

abbrev Seq := ℕ → ℕ
abbrev Par := Seq × Seq

theorem basic_closed : IsClosed {q : Seq | ∀ n, 2 ≤ q n} := by
  have eq : {q : Seq | ∀ n, 2 ≤ q n} = ⋂ n : ℕ, (fun q : Seq => q n) ⁻¹' Set.Ici 2 := by
    ext q
    simp
  rw [eq]
  exact isClosed_iInter fun n => isClosed_Ici.preimage (continuous_apply n)

theorem digit_borel : MeasurableSet {p : Par | IsCantorDigitSequence p.1 p.2} := by
  let low (n : ℕ) (p : Par) := p.2 n < p.1 n
  let notMax (n : ℕ) (p : Par) := p.2 n + 1 ≠ p.1 n
  have lowCl (n : ℕ) : IsClopen {p : Par | low n p} := by
    let e (p : Par) : ℕ × ℕ := (p.2 n, p.1 n)
    have hc : Continuous e :=
      ((continuous_apply n).comp continuous_snd).prodMk ((continuous_apply n).comp continuous_fst)
    exact (isClopen_discrete {u : ℕ × ℕ | u.1 < u.2}).preimage hc
  have maxCl (n : ℕ) : IsClopen {p : Par | notMax n p} := by
    let e (p : Par) : ℕ × ℕ := (p.2 n, p.1 n)
    have hc : Continuous e :=
      ((continuous_apply n).comp continuous_snd).prodMk ((continuous_apply n).comp continuous_fst)
    exact (isClopen_discrete {u : ℕ × ℕ | u.1 + 1 ≠ u.2}).preimage hc
  have form : {p : Par | IsCantorDigitSequence p.1 p.2} =
      (⋂ n : ℕ, {p : Par | low n p}) ∩
        ⋂ N : ℕ, ⋃ n : ℕ, if N ≤ n then {p : Par | notMax n p} else ∅ := by
    ext p
    classical
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    unfold IsCantorDigitSequence low notMax
    apply and_congr_right
    intro _
    apply forall_congr'
    intro N
    apply exists_congr
    intro n
    by_cases h : N ≤ n <;> simp [h]
  rw [form]
  apply (MeasurableSet.iInter fun n => (lowCl n).isClosed.measurableSet).inter
  apply MeasurableSet.iInter
  intro N
  apply MeasurableSet.iUnion
  intro n
  split_ifs
  · exact (maxCl n).isClosed.measurableSet
  · exact MeasurableSet.empty

end CantorBorel
