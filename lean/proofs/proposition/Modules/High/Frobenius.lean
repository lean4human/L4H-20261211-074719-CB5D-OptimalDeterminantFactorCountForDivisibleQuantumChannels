import High.Swap
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Residual
variable {n : Type} [Fintype n]

theorem pair_flip (R E : M n) : pair E R = conj (pair R E) := by
  unfold pair
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

theorem pair_diag (R : M n) : pair R R = (hs R : ℂ) := by
  have h := congrArg Complex.im (pair_flip R R)
  rw [Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im];linarith

theorem hs_pos (R : M n) : 0 ≤ hs R := by
  change 0 ≤ (pair R R).re
  rw [pair_entry,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem two_swaps (R E : M n) :
    hs (Rᴴ*E) + hs (R*Eᴴ) ≤ hs R * hs E + Complex.normSq (pair R E) := by
  have h := wedge_nonneg (tens R E)
  have eq : tot (fun i k j l => conj (tens R E i k j l)*wedge (tens R E) i k j l) =
      pair R R * pair E E - pair (Rᴴ*E) (Rᴴ*E) - pair (R*Eᴴ) (R*Eᴴ) +
      pair R E * pair E R := by
    rw [← tensor_pair,← contractRow,← contractCol,← tensor_pair R E E R]
    simp only [tot,wedge,tens, mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    apply congrArg
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  rw [eq,pair_diag,pair_diag,pair_diag,pair_diag,pair_flip R E,Complex.mul_conj] at h
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  linarith

theorem adj_hs (R : M n) : hs Rᴴ = hs R := by
  unfold hs
  rw [conjTranspose_conjTranspose,trace_mul_comm]

theorem square_bound (R : M n) : (trace (R*R)).re ≤ hs R := by
  have a := hs_pos (R-Rᴴ)
  have e : trace (Rᴴ*Rᴴ) = conj (trace (R*R)) := by
    rw [← conjTranspose_mul,trace_conjTranspose]; rfl
  unfold hs at a ⊢
  rw [conjTranspose_sub,conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,trace_sub,trace_sub,trace_sub,e,trace_mul_comm R Rᴴ] at a
  simp only [Complex.sub_re,Complex.conj_re] at a
  linarith

def curvature (R E : M n) : ℝ :=
  4*(hs (Rᴴ*E) + hs (R*Eᴴ) + (trace (Rᴴ*E*(Rᴴ*E))).re)

theorem curvature_bound (R E : M n) :
    curvature R E ≤ 6*(hs R*hs E+Complex.normSq (pair R E)) := by
  have h := square_bound ((R*Eᴴ)ᴴ)
  rw [adj_hs,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,trace_mul_comm E] at h
  simp only [Matrix.mul_assoc] at h
  have g := square_bound (Rᴴ*E)
  unfold curvature
  simp only [Matrix.mul_assoc] at g ⊢
  linarith only [g,h,two_swaps R E]

end Residual
