import High.Frobenius
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Residual
variable {n : Type} [Fintype n]
def energy (R : M n) : ℝ := (trace (Rᴴ*R*(Rᴴ*R))).re
def mix (R E : M n) : M n := Rᴴ*E + Eᴴ*R
def mid (R E : M n) : M n := R + (1/2 : ℂ) • E
def slope (R E : M n) : ℝ := 4*(trace (Rᴴ*R*(Rᴴ*E))).re

theorem alternate (R E : M n) : curvature R E =
    2*(trace (mix R E * mix R E)).re + 4*(trace (Rᴴ*R*(Eᴴ*E))).re := by
  have sq : trace (Eᴴ*R*(Eᴴ*R)) = conj (trace (Rᴴ*E*(Rᴴ*E))) := by
    rw [← Complex.star_def,← trace_conjTranspose]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  have cy : trace (E*Rᴴ*(R*Eᴴ)) = trace (Rᴴ*R*(Eᴴ*E)) := by
    rw [Matrix.mul_assoc,trace_mul_comm E]
    simp only [Matrix.mul_assoc]
  unfold curvature hs mix
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    sq,trace_mul_comm (Rᴴ*E) (Eᴴ*R)]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,cy,Complex.add_re,Complex.conj_re]
  ring

theorem linear (R E : M n) : slope R E = 2*(trace (Rᴴ*R*mix R E)).re := by
  have eq : trace (Rᴴ*R*(Eᴴ*R)) = conj (trace (Rᴴ*R*(Rᴴ*E))) := by
    rw [← Complex.star_def,← trace_conjTranspose]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose]
    rw [trace_mul_comm]
  unfold slope mix
  rw [Matrix.mul_add,trace_add,eq,Complex.add_re,Complex.conj_re]
  ring

theorem mid_mul (R E : M n) :
    (mid R E)ᴴ*mid R E = Rᴴ*R + (1/2:ℂ) • mix R E + (1/4:ℂ) • (Eᴴ*E) := by
  have h : star (1/2:ℂ) = (1/2:ℂ) := by simp
  simp only [mid,mix,conjTranspose_add,conjTranspose_smul,h,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,show (1/2:ℂ)*(1/2)=1/4 by norm_num]
  abel

theorem mid_mix (R E : M n) : mix (mid R E) E = mix R E + Eᴴ*E := by
  have h : star (1/2:ℂ) = (1/2:ℂ) := by simp
  have twice : (1/2:ℂ) • (Eᴴ*E) + (1/2:ℂ) • (Eᴴ*E) = Eᴴ*E := by
    rw [← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul]
  unfold mix mid
  rw [conjTranspose_add,conjTranspose_smul,h,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul]
  calc
    _ = Rᴴ*E + Eᴴ*R + ((1/2:ℂ) • (Eᴴ*E) + (1/2:ℂ) • (Eᴴ*E)) := by abel
    _ = _ := by rw [twice]

theorem quadrature (R E : M n) :
    energy (R+E) - energy R = slope R E + curvature R E / 6 + curvature (mid R E) E / 3 := by
  rw [alternate,alternate,mid_mul,mid_mix,linear]
  have eq : (R+E)ᴴ*(R+E) = Rᴴ*R+mix R E+Eᴴ*E := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,mix]
    abel
  unfold energy
  rw [eq]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    trace_mul_comm (Eᴴ*E) (mix R E),trace_mul_comm (Eᴴ*E) (Rᴴ*R),
    trace_mul_comm (mix R E) (Rᴴ*R)]
  norm_num
  ring

end Residual
