import Distribution

open Filter Topology

namespace CantorBorel

theorem no_expectation_divergence {q : ℕ → ℕ} (basic : ∀ n, 2 ≤ q n)
    (hs : Summable (fun n => 1 / (q n : ℝ))) (D : List ℕ) (hne : D ≠ []) :
    ¬ Tendsto (cantorBlockExpectation q D) atTop atTop := by
  have hterm (j : ℕ) :
      (if ∀ i : Fin D.length, D.get i < q (j + i) then
        1 / ∏ i ∈ Finset.range D.length, (q (j + i) : ℝ) else 0) ≤ 1 / (q j : ℝ) := by
    split_ifs
    · have hpos : (0 : ℝ) < q j := by exact_mod_cast (by have := basic j; omega : 0 < q j)
      have hle : (q j : ℝ) ≤ ∏ i ∈ Finset.range D.length, (q (j + i) : ℝ) := by
        have hi : 0 ∈ Finset.range D.length := Finset.mem_range.mpr (List.length_pos_iff.mpr hne)
        have hn : q (j + 0) ≤ ∏ i ∈ Finset.range D.length, q (j + i) :=
          Finset.single_le_prod (f := fun i => q (j + i))
            (fun i _ => by have := basic (j+i); omega) hi
        simpa only [Nat.cast_prod, add_zero] using
          (Nat.cast_le.mpr hn : (q (j+0) : ℝ) ≤ (↑(∏ i ∈ Finset.range D.length, q (j+i)) : ℝ))
      exact one_div_le_one_div_of_le hpos hle
    · positivity
  have hsum (n : ℕ) : cantorBlockExpectation q D n ≤ ∑' j, 1 / (q j : ℝ) := by
    unfold cantorBlockExpectation
    exact (Finset.sum_le_sum fun j _ => hterm j).trans
      (hs.sum_le_tsum (Finset.range n) (fun j _ => by positivity))
  intro h
  have hev := tendsto_atTop.mp h ((∑' j, 1 / (q j : ℝ)) + 1)
  obtain ⟨n,hn⟩ := hev.exists
  linarith [hsum n]

theorem zero_not_distribution (q : ℕ → ℕ) :
    ¬ IsCantorDistributionNormal q (fun _ => 0) := by
  intro h
  have hz : cantorSeriesValue q (fun _ => 0) = 0 := by simp [cantorSeriesValue]
  unfold IsCantorDistributionNormal at h
  have hfrac := (cdf_rational _).mp h (1 / 2) (by norm_num) (by norm_num)
  have hfreq : ∀ n : ℕ, 1 ≤ n →
      frequency (fun n => cantorPrefixProduct q (n + 1) * cantorSeriesValue q (fun _ => 0)) (1/2) n = 1 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    norm_num [frequency,hz,div_self hn']
  have heq : (fun n => frequency
      (fun n => cantorPrefixProduct q (n + 1) * cantorSeriesValue q (fun _ => 0)) (1/2) n) =ᶠ[atTop]
      fun _ : ℕ => (1:ℝ) := eventually_atTop.mpr ⟨1,hfreq⟩
  push_cast at hfrac
  have hm := tendsto_nhds_unique (hfrac.congr' heq) tendsto_const_nhds
  norm_num at hm

theorem excludes_summable {q : ℕ → ℕ} (basic : ∀ n, 2 ≤ q n)
    (hs : Summable (fun n => 1 / (q n : ℝ))) :
    q ∉ normalityCoincidenceSet := by
  intro h
  have digit : IsCantorDigitSequence q (fun _ => 0) := by
    refine ⟨fun n => by change 0 < q n; have := basic n; omega,
      fun N => ⟨N, le_rfl, by change 1 ≠ q N; have := basic N; omega⟩⟩
  have normal : IsCantorNormal q (fun _ => 0) := by
    intro D hne H
    exact (no_expectation_divergence basic hs D hne H).elim
  exact zero_not_distribution q ((h.2 _ digit).mp normal)

end CantorBorel
