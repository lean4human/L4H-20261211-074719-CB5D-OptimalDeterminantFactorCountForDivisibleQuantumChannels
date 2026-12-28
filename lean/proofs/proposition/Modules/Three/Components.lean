import Three.Pivot
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace ThreeAudit

def hs (B : Mat) := (trace (Bᴴ*B)).re
def jump (B C : Mat) : Mat := B + Complex.I • C
def moment (L : Mat) :=
  (6*trace (Lᴴ*L*(Lᴴ*L)) + 4*trace (Lᴴ*L)^2 +
    2*(Complex.normSq (trace (L*L)) : ℂ) : ℂ).re

theorem real_dot (B C : Mat) (b : Bᴴ=B) (c : Cᴴ=C) :
    trace (B*C) = (dot B C : ℂ) := by
  have h : conj (trace (B*C)) = trace (B*C) := by
    change star (trace (B*C)) = _
    rw [← trace_conjTranspose,conjTranspose_mul,b,c,trace_mul_comm]
  have r := congrArg Complex.im h
  rw [Complex.conj_im] at r
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith only [r]

theorem jump_norm (B C : Mat) (b : Bᴴ=B) (c : Cᴴ=C) :
    trace ((jump B C)ᴴ * jump B C) = ((dot B B + dot C C : ℝ) : ℂ) := by
  simp only [jump,conjTranspose_add,conjTranspose_smul,b,c,Complex.star_def,Complex.conj_I,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
    trace_smul,smul_eq_mul,trace_mul_comm C B,real_dot B B b b,real_dot C C c c,
    Complex.ofReal_add,neg_mul]
  linear_combination -(dot C C : ℂ)*Complex.I_mul_I

theorem jump_tau (B C : Mat) (b : Bᴴ=B) (c : Cᴴ=C) :
    Complex.normSq (trace (jump B C * jump B C)) =
      (dot B B-dot C C)^2+4*(dot B C)^2 := by
  simp only [jump,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,trace_mul_comm C B,
    real_dot B B b b,real_dot C C c c,real_dot B C b c]
  simp [Complex.normSq_apply]
  ring

theorem jump_comm (B C : Mat) (b : Bᴴ=B) (c : Cᴴ=C) :
    (jump B C)ᴴ * jump B C - jump B C * (jump B C)ᴴ =
    (2*Complex.I) • (B*C-C*B) := by
  simp only [jump,conjTranspose_add,conjTranspose_smul,b,c,Complex.star_def,Complex.conj_I,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  simp only [neg_smul,smul_add,smul_neg,smul_sub,two_mul,add_smul]
  abel

theorem jump_excess (B C : Mat) (b : Bᴴ=B) (c : Cᴴ=C) (h : trace (jump B C)=0) :
    moment (jump B C) = 9*(dot B B+dot C C)^2 +
      4*(2*hs (B*C-C*B)-3*(dot B B*dot C C - (dot B C)^2)) := by
  have skew : (B*C-C*B)ᴴ = -(B*C-C*B) := by
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,b,c,neg_sub]
  have two : 2*Complex.I*(2*Complex.I) = -4 := by
    linear_combination 4*Complex.I_mul_I
  unfold moment hs
  rw [identity _ h,jump_comm B C b c,jump_norm B C b c,jump_tau B C b c,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,two,trace_smul,skew,
    Matrix.neg_mul,trace_neg]
  simp [smul_eq_mul,pow_two]
  ring

end ThreeAudit
