import Target
import Finalize

open MeasureTheory

theorem wishpool_solution : wishpool_target_prop := by
  have h : MeasurableSet normalityCoincidenceSet := by
    rw [CantorBorel.coincidence_eq]
    exact CantorBorel.basic_closed.measurableSet.inter CantorBorel.extended_failure_borel.compl
  rw [BorelSpace.measurable_eq (α := ℕ → ℕ)] at h
  exact h
