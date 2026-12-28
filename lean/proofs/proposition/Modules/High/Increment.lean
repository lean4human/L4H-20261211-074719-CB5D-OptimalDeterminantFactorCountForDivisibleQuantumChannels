import High.Quartic
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Residual
variable {n : Type} [Fintype n]

theorem mid_pair {R E : M n} (h : pair R E = 0) :
    pair (mid R E) E = (1/2:ℂ) * (hs E:ℂ) := by
  have q : star (1/2:ℂ) = (1/2:ℂ) := by simp
  unfold mid pair
  rw [conjTranspose_add,conjTranspose_smul,q,Matrix.add_mul,Matrix.smul_mul,trace_add,
    trace_smul,smul_eq_mul]
  change pair R E + _ * pair E E = _
  rw [h,pair_diag,zero_add]

theorem mid_sq {R E : M n} (h : pair R E = 0) :
    hs (mid R E) = hs R + hs E / 4 := by
  have hz : trace (mix R E) = 0 := by
    rw [mix,trace_add]
    change pair R E + pair E R = 0
    rw [pair_flip R E,h,map_zero,add_zero]
  unfold hs
  rw [mid_mul,trace_add,trace_add,trace_smul,trace_smul,hz,smul_zero,add_zero,smul_eq_mul]
  norm_num
  ring

theorem increment (R E : M n) (h : pair R E = 0) (flat : slope R E = 0) :
    energy (R+E) - energy R ≤ 3*hs R*hs E + (hs E)^2 := by
  have a := curvature_bound R E
  rw [h,map_zero,add_zero] at a
  have b := curvature_bound (mid R E) E
  rw [mid_sq h,mid_pair h,Complex.normSq_mul,Complex.normSq_ofReal] at b
  norm_num at b
  rw [quadrature,flat]
  linarith only [a,b]

section
variable [DecidableEq n]
def model (i : n) (r s : ℂ) : M n :=
  diagonal (fun j => if j=i then r else s)

lemma weighted (E : M n) (i : n) (f : n → ℂ) (s : ℂ)
    (hk : E i i = 0) (ht : trace E = 0) (rest : ∀ j, j ≠ i → f j = s) :
    trace (diagonal f * E) = 0 := by
  calc
    _ = s * trace E := by
      simp only [trace,diag_apply,diagonal_mul,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j=i
      · rw [hj,hk,mul_zero,mul_zero]
      · rw [rest j hj]
    _ = 0 := by rw [ht,mul_zero]

theorem diagonal_pair (E : M n) (i : n) (r s : ℂ)
    (hk : E i i = 0) (ht : trace E = 0) :
    pair (model i r s) E = 0 := by
  rw [pair,model,diagonal_conjTranspose]
  apply weighted E i _ (star s) hk ht
  intro j hj
  simp [hj]

theorem diagonal_slope (E : M n) (i : n) (r s : ℂ)
    (hk : E i i = 0) (ht : trace E = 0) :
    slope (model i r s) E = 0 := by
  have h : trace ((model i r s)ᴴ*model i r s*((model i r s)ᴴ*E)) = 0 := by
    rw [← Matrix.mul_assoc,model,diagonal_conjTranspose,diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    apply weighted E i _ (star s*s*star s) hk ht
    intro j hj
    simp [hj]
  rw [slope,h,Complex.zero_re,mul_zero]

theorem model_increment (E : M n) (i : n) (r s : ℂ)
    (hk : E i i = 0) (ht : trace E = 0) :
    energy (model i r s + E) - energy (model i r s) ≤
      3*hs (model i r s)*hs E + (hs E)^2 :=
  increment _ _ (diagonal_pair E i r s hk ht) (diagonal_slope E i r s hk ht)
end

end Residual
