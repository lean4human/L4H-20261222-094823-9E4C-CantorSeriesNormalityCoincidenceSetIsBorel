import FiniteBorel
import HingeEquiv

open Filter Topology

namespace CantorBorel

theorem stat_normalized (s : Stat) (x : Seq) (hd : Tendsto s.weight atTop atTop) :
    s.converges x ↔ Tendsto (fun n => s.value x n / s.weight n) atTop (𝓝 s.center) := by
  obtain ⟨N,hN⟩ := diverge_eventually s hd 1
  have weightEventually : ∀ᶠ n in atTop, s.weight n ≠ 0 :=
    eventually_atTop.mpr ⟨N,fun n hn => ne_of_gt (zero_lt_one.trans_le (hN n hn))⟩
  have e : (fun n => s.error x n / s.weight n) =ᶠ[atTop]
      fun n => s.value x n / s.weight n - s.center := by
    filter_upwards [weightEventually] with n hn
    unfold Stat.error
    field_simp
  unfold Stat.converges
  constructor
  · intro h
    have ht := h.congr' e
    have plus := ht.add_const s.center
    simpa only [sub_add_cancel,zero_add] using plus
  · intro h
    have ht := h.sub_const s.center
    simpa only [sub_self] using ht.congr' e.symm

def blockActive (q : Seq) (D : List ℕ) : Prop :=
  D ≠ [] ∧ Tendsto (cantorBlockExpectation q D) atTop atTop

theorem block_active_meas (D : List ℕ) :
    MeasurableSet {q : Seq | blockActive q D} := by
  by_cases hD : D ≠ []
  · simpa [blockActive,hD] using measurable_divergence _ (meas_expectation D)
  · have eq : {q : Seq | blockActive q D} = ∅ := by ext; simp [blockActive,hD]
    rw [eq]; exact MeasurableSet.empty

theorem normal_iff_stats (q x : Seq) :
    IsCantorNormal q x ↔ ∀ D : List ℕ, blockActive q D → (blockStat q D).converges x := by
  constructor
  · intro h D ha
    exact (stat_normalized _ x ha.2).mpr (h D ha.1 ha.2)
  · intro h D hn hd
    exact (stat_normalized _ x hd).mp (h D ⟨hn,hd⟩)

theorem block_weight_meas (D : List ℕ) (n : ℕ) :
    Measurable (fun q : Seq => (blockStat q D).weight n) := meas_expectation D n

theorem block_error_meas (D : List ℕ) (x : Seq) (n : ℕ) :
    Measurable (fun q : Seq => (blockStat q D).error x n) := by
  change Measurable (fun q : Seq => (cantorBlockCount x D n : ℝ) - 1*cantorBlockExpectation q D n)
  exact measurable_const.sub (measurable_const.mul (meas_expectation D n))

def unitRationals := {b : ℚ // 0 ≤ b ∧ b ≤ 1}

instance : Nonempty unitRationals := ⟨⟨0,le_rfl,by norm_num⟩⟩
instance : Countable unitRationals := inferInstanceAs (Countable {b : ℚ // 0 ≤ b ∧ b ≤ 1})

def TailNormal (q x : Seq) : Prop :=
  ∀ b : unitRationals, (hingeStat (b.val:ℝ) q).converges x

theorem tailNormal_iff (q x : Seq) (basic : ∀ n, 2 ≤ q n)
    (hx : IsCantorDigitSequence q x) :
    TailNormal q x ↔ IsCantorDistributionNormal q x := by
  let y (n : ℕ) := tailValue q x (n+1)
  have nonneg (n : ℕ) : 0 ≤ y n := (tail_range q x basic (n+1)).1
  have upper (n : ℕ) : y n < 1 := tail_lt_one q x basic hx (n+1)
  have fractEq (n : ℕ) : Int.fract (y n) = y n := Int.fract_eq_self.mpr ⟨nonneg n, upper n⟩
  have orbit (b : ℝ) (N : ℕ) :
      rawFreq y b N = frequency (fun n => cantorPrefixProduct q (n+1) * cantorSeriesValue q x) b N := by
    unfold rawFreq frequency
    simp_rw [tail_orbit q x basic hx]
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> norm_num
  constructor
  · intro h
    apply (cdf_rational _).mpr
    have hh (b : ℚ) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) :
        Tendsto (hingeAvg y (b:ℝ)) atTop (𝓝 ((b:ℝ)^2/2)) := by
      exact (stat_normalized _ _ (hinge_diverge (b:ℝ) q)).mp (h ⟨b,h₀,h₁⟩)
    intro b h₀ h₁
    have hf := hinge_to_cdf y nonneg hh b h₀ h₁
    simpa only [orbit] using hf
  · intro h
    have hh (b : ℝ) (h₀ : 0 ≤ b) (h₁ : b ≤ 1) :
        Tendsto (fun N => rawFreq y b N) atTop (𝓝 b) := by
      by_cases hz : b = 0
      · subst b
        have eq : (fun N => rawFreq y 0 N) = fun _ => (0:ℝ) := by
          funext N
          simp [rawFreq,not_lt_of_ge (nonneg _)]
        rw [eq]; exact tendsto_const_nhds
      · have hh := h 0 b le_rfl (lt_of_le_of_ne h₀ (Ne.symm hz)) h₁
        have eq (N : ℕ) :
            (((Finset.range N).filter (fun n => 0 ≤ Int.fract (cantorPrefixProduct q (n+1)*cantorSeriesValue q x) ∧
                Int.fract (cantorPrefixProduct q (n+1)*cantorSeriesValue q x) < b)).card : ℝ) / N =
              rawFreq y b N := by
          rw [orbit]
          simp [frequency,Int.fract_nonneg]
        simpa only [eq,sub_zero] using hh
    intro b
    apply (stat_normalized _ _ (hinge_diverge (b.val:ℝ) q)).mpr
    exact cdf_to_hinge y nonneg hh (b.val:ℝ) (by exact_mod_cast b.prop.1) (by exact_mod_cast b.prop.2)

end CantorBorel
