import High.Increment
import Mathlib.Analysis.Complex.Basic
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Residual
variable {n : Type} [Fintype n]

theorem hs_sum (R : M n) : hs R = ∑ i, ∑ j, ‖R i j‖^2 := by
  change (pair R R).re = _
  rw [pair_entry,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem square_trace (R : M n) : ‖trace (R*R)‖ ≤ hs R := by
  simp only [trace,diag_apply,mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, ‖R i j‖ * ‖R j i‖ := by
      apply le_trans (norm_sum_le _ _)
      exact sum_le_sum fun i _ => by simpa only [norm_mul] using
        (norm_sum_le (univ : Finset n) (fun j => R i j*R j i))
    _ ≤ ∑ i, ∑ j, (‖R i j‖^2/2 + ‖R j i‖^2/2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by linarith only [sq_nonneg (‖R i j‖-‖R j i‖)]
    _ = hs R := by
      have h : (∑ i, ∑ j, ‖R j i‖^2) = ∑ i, ∑ j, ‖R i j‖^2 := sum_comm
      simp only [sum_add_distrib,← Finset.sum_div,h,hs_sum]
      ring

theorem tau_step (L E : M n) (hz : trace (L*E) = 0) :
    ‖trace ((L+E)*(L+E))‖ ≤ ‖trace (L*L)‖ + hs E := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    trace_mul_comm E L,hz,add_zero,zero_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (square_trace E))

theorem orthogonal_sum (R E : M n) (hz : pair R E=0) :
    hs (R+E) = hs R + hs E := by
  unfold hs
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_add,show trace (Rᴴ*E) = 0 from hz,show trace (Eᴴ*R) = 0 from
      (pair_flip R E).trans (by rw [hz,map_zero]),add_zero,zero_add,Complex.add_re]

def moments (h : ℝ) (L : M n) : ℝ :=
  h*energy L+4*(hs L)^2+2*‖trace (L*L)‖^2

theorem moment_step {ι : Type} [Fintype ι] [DecidableEq ι]
    (L F : M n) (E : M ι) (i : ι) (r s : ℂ)
    (h : ℝ) (hh : 0 ≤ h)
    (hi : E i i = 0) (he : trace E = 0)
    (htr : trace (L*F) = 0) (hperp : pair L F = 0) (hd : hs F = hs E)
    (hS : energy (L+F) - energy L = energy (model i r s + E) - energy (model i r s)) :
    moments h (L+F) ≤ moments h L + (3*h*hs (model i r s)+8*hs L+4*‖trace (L*L)‖)*hs E
      + (h+6)*(hs E)^2 := by
  have hτ := pow_le_pow_left₀ (norm_nonneg _) (tau_step L F htr) 2
  rw [hd] at hτ
  have inc := mul_le_mul_of_nonneg_left (model_increment E i r s hi he) hh
  rw [← hS] at inc
  unfold moments
  rw [orthogonal_sum L F hperp,hd]
  linarith only [inc,hτ]

end Residual
