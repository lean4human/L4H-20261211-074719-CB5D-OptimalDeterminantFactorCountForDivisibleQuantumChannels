import TraceMoments
import Three.FindAxes
import Mathlib.Analysis.Matrix.Order
open Matrix MomentAudit
open scoped Kronecker ComplexConjugate ComplexOrder
noncomputable section
namespace ThreeAudit
abbrev Pair := Fin 3 × Fin 3
abbrev Channel := Matrix Pair Pair ℂ
def liftU (U : Mat) : Channel := lr U Uᴴ

theorem lr_prod (A B C D : Mat) : lr A B * lr C D = lr (A*C) (D*B) := by
  rw [lr,lr,lr,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul]

theorem lift_star (U : Mat) : (liftU U)ᴴ = lr Uᴴ U := by
  rw [liftU,lr,lr,conjTranspose_kronecker,transpose_conjTranspose,
    ← conjTranspose_transpose,conjTranspose_conjTranspose]

theorem lift_one {U : Mat} (h : Uᴴ*U=1) : (liftU U)ᴴ * liftU U = 1 := by
  rw [lift_star,liftU,lr_prod,h,lr,transpose_one,one_kronecker_one]

theorem lift_two {U : Mat} (h : U*Uᴴ=1) : liftU U * (liftU U)ᴴ = 1 := by
  rw [lift_star,liftU,lr_prod,h,lr,transpose_one,one_kronecker_one]

theorem lift_lr (U A B : Mat) :
    (liftU U)ᴴ * lr A B * liftU U = lr (Uᴴ*A*U) (Uᴴ*B*U) := by
  rw [lift_star,liftU,lr_prod,lr_prod,Matrix.mul_assoc Uᴴ B U]

theorem negTwice_change (L U : Mat) (h : U*Uᴴ=1) (h' : Uᴴ*U=1) :
    negTwice (Uᴴ*L*U) = (liftU U)ᴴ * negTwice L * liftU U := by
  have hadj : (Uᴴ*L*U)ᴴ = Uᴴ*Lᴴ*U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have e : (Uᴴ*L*U)ᴴ * (Uᴴ*L*U) = Uᴴ*(Lᴴ*L)*U := by
    rw [hadj,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ * Lᴴ) U Uᴴ,h,
      Matrix.mul_one,Matrix.mul_assoc Uᴴ Lᴴ L]
  rw [hadj] at e
  simp only [negTwice,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,lift_lr,
    Matrix.mul_one,h',e,hadj]

theorem lr_scale (A B : Mat) (c : ℂ) :
    lr (c • A) B = c • lr A B ∧ lr A (c • B) = c • lr A B := by
  simp only [lr,transpose_smul,smul_kronecker,kronecker_smul,and_self]

theorem negTwice_scale (L : Mat) (w : ℂ) :
    negTwice (w • L) = (Complex.normSq w : ℂ) • negTwice L := by
  rw [negTwice,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    (lr_scale ..).1,(lr_scale (1 : Mat) ..).2,(lr_scale L ..).1,(lr_scale L Lᴴ _).2,
    (lr_scale Lᴴ ..).1,(lr_scale Lᴴ L _).2,smul_smul,smul_smul,mul_comm w (star w),
    Complex.star_def,← Complex.normSq_eq_conj_mul_self, negTwice,smul_sub,smul_sub,smul_add]

theorem transport_bound (L U : Mat) (h : U*Uᴴ=1) (h' : Uᴴ*U=1)
    (l : ℝ) (w : ℂ) (b : ((l:ℂ) • (1:Channel) - negTwice L).PosSemidef) :
    (((Complex.normSq w*l:ℝ):ℂ) • (1:Channel) - negTwice (Uᴴ*(w • L)*U)).PosSemidef := by
  have t := (b.smul (show (0:ℂ) ≤ (Complex.normSq w:ℂ) by
    exact_mod_cast Complex.normSq_nonneg w)).conjTranspose_mul_mul_same (liftU U)
  rw [smul_sub,smul_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,lift_one h'] at t
  rw [negTwice_change _ _ h h',negTwice_scale,Complex.ofReal_mul]
  exact t

end ThreeAudit
