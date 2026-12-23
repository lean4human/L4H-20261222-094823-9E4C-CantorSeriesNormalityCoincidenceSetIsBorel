import HingeCDF

open Filter Topology

namespace CantorBorel

noncomputable def hingeAvg (y : ℕ → ℝ) (b : ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, hinge b (y j)) / N

theorem hinge_to_cdf (y : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ y n) (h : ∀ b : ℚ, 0 ≤ b → b ≤ 1 →
    Tendsto (hingeAvg y b) atTop (𝓝 ((b:ℝ)^2/2))) :
    ∀ b : ℚ, 0 ≤ b → b ≤ 1 → Tendsto (fun N => rawFreq y b N) atTop (𝓝 (b:ℝ)) := by
  intro b hb₀ hb₁
  by_cases hzero : b = 0
  · subst b
    have eq : (fun N => rawFreq y (0:ℝ) N) = fun _ => (0:ℝ) := by
      funext N
      simp [rawFreq,not_lt_of_ge (nonneg _)]
    rw [Rat.cast_zero]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun N => (congrFun eq N).symm)
  · have hb : (0:ℝ) < (b:ℝ) := by exact_mod_cast lt_of_le_of_ne hb₀ (Ne.symm hzero)
    rw [Metric.tendsto_atTop]
    intro δ hd
    obtain ⟨a,ha,hlt⟩ := exists_rat_btwn (max_lt hb (by linarith) :
      max 0 ((b:ℝ)-δ/2) < (b:ℝ))
    have ha₀ : (0:ℝ) ≤ a := (le_max_left _ _).trans ha.le
    have hclose : (b:ℝ)-δ/2 < a := (le_max_right _ _).trans_lt ha
    have hax := h a (by exact_mod_cast ha₀) (by exact_mod_cast hlt.le.trans (show (b:ℝ) ≤ 1 by exact_mod_cast hb₁))
    have hbx := h b hb₀ hb₁
    have lowerLimit : Tendsto (fun N => (hingeAvg y b N-hingeAvg y a N)/((b:ℝ)-a)) atTop
        (𝓝 (((b:ℝ)+(a:ℝ))/2)) := by
      have t := (hbx.sub hax).div_const ((b:ℝ)-a)
      have eq : ((b:ℝ)^2/2-(a:ℝ)^2/2)/((b:ℝ)-a) = ((b:ℝ)+a)/2 := by
        field_simp
        ring
      rwa [eq] at t
    obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp lowerLimit (δ/2) (by positivity)
    by_cases hend : b=1
    · refine ⟨L,fun n hn => ?_⟩
      have low := hL n hn
      have bound := (raw_bounded_by_hinge y (a:ℝ) (b:ℝ) hlt n).1
      change ((hingeAvg y b n-hingeAvg y a n)/((b:ℝ)-a)) ≤ rawFreq y b n at bound
      rw [Real.dist_eq,abs_lt] at low ⊢
      have up := (rawFreq_range y b n).2
      have beq : (b:ℝ)=1 := by exact_mod_cast hend
      constructor <;> linarith [low.1,low.2]
    · have hb' : (b:ℝ) < 1 := by exact_mod_cast lt_of_le_of_ne hb₁ hend
      obtain ⟨c,hbc,hc⟩ := exists_rat_btwn (lt_min hb' (by linarith) :
        (b:ℝ) < min 1 ((b:ℝ)+δ/2))
      have hc₀ : (0:ℝ) ≤ c := hb.le.trans hbc.le
      have hc₁ : (c:ℝ) ≤ 1 := hc.le.trans (min_le_left _ _)
      have hcClose : (c:ℝ) < (b:ℝ)+δ/2 := hc.trans_le (min_le_right _ _)
      have hcx := h c (by exact_mod_cast hc₀) (by exact_mod_cast hc₁)
      have upperLimit : Tendsto (fun N => (hingeAvg y c N-hingeAvg y b N)/((c:ℝ)-b)) atTop
          (𝓝 (((c:ℝ)+(b:ℝ))/2)) := by
        have t := (hcx.sub hbx).div_const ((c:ℝ)-b)
        have eq : ((c:ℝ)^2/2-(b:ℝ)^2/2)/((c:ℝ)-b) = ((c:ℝ)+b)/2 := by
          field_simp
          ring
        rwa [eq] at t
      obtain ⟨U,hU⟩ := Metric.tendsto_atTop.mp upperLimit (δ/2) (by positivity)
      refine ⟨max L U, fun n hn => ?_⟩
      have low := hL n ((le_max_left _ _).trans hn)
      have up := hU n ((le_max_right _ _).trans hn)
      have b₁ := (raw_bounded_by_hinge y (a:ℝ) (b:ℝ) hlt n).1
      have b₂ := (raw_bounded_by_hinge y (b:ℝ) (c:ℝ) hbc n).2
      change ((hingeAvg y b n-hingeAvg y a n)/((b:ℝ)-a)) ≤ rawFreq y b n at b₁
      change rawFreq y b n ≤ ((hingeAvg y c n-hingeAvg y b n)/((c:ℝ)-b)) at b₂
      rw [Real.dist_eq,abs_lt] at low up ⊢
      constructor <;> linarith [low.1,up.2]

end CantorBorel
