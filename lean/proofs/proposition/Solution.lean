import Target
import JumpSpectrum
import Three.DimensionThree
import PhysicalBounds
import DimensionHigh
import Sharpness

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ d : ℕ, 0 < d → IsGreatest {k | CB5D.IsAdmissible d k} (2 * d - 2)
  intro d hd
  by_cases h₁ : d = 1
  · subst d
    exact CB5D.dimension_one
  apply CB5D.greatest_of_endpoint (by omega)
  by_cases h₂ : d = 2
  · subst d
    exact CB5D.dimension_two_admissible
  by_cases h₃ : d = 3
  · subst d
    exact CB5D.dimension_three_admissible
  have h₄ : 4 ≤ d := by omega
  have hm : d = 2+(d-2) := by omega
  exact CB5D.dimension_high_admissible h₄ hm (CB5D.all_physical_bounds h₄ hm)
