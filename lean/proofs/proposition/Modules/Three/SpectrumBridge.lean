import Three.Covariance
import Three.ChoosePhase
open Matrix Finset MomentAudit
open scoped ComplexOrder
noncomputable section
namespace ThreeAudit
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Columns (ι : Type) := Matrix Pair ι ℂ
def specDiag (f : ι → ℝ) := diagonal (fun i => (f i : ℂ))

theorem scaled_spectrum (L U : Mat) (h : U*Uᴴ=1) (h' : Uᴴ*U=1) (w : ℂ)
    (V : Columns ι) (f : ι → ℝ) (hv : Vᴴ*V=1)
    (d : negTwice L = V * specDiag f * Vᴴ) :
    ∃ Y : Columns ι, Yᴴ*Y=1 ∧
    negTwice (Uᴴ*(w • L)*U) = Y * specDiag (fun i => Complex.normSq w * f i) * Yᴴ := by
  have dd : specDiag (fun i => Complex.normSq w*f i) = (Complex.normSq w:ℂ) • specDiag f := by
    ext i j
    by_cases e : i=j <;> simp [specDiag,e]
  refine ⟨(liftU U)ᴴ*V,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Vᴴ, lift_two h, Matrix.mul_one,hv]
  rw [negTwice_change (w • L) U h h',negTwice_scale,d,dd,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]

theorem actual_moments {x y z : ℝ} (hu : x^2+y^2+z^2=1)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C)=0)
    (V : Columns ι) (f : ι → ℝ) (hv : Vᴴ*V=1)
    (d : negTwice (jump (diag3 x y z) C) = V * specDiag f * Vᴴ) :
    ∑ i, f i = 6*(1+dot C C) ∧
    ∑ i, f i^2 = moment (jump (diag3 x y z) C) := by
  let H := jump (diag3 x y z) C
  change negTwice H = _ at d
  have tr (D : Matrix ι ι ℂ) : trace (V*D*Vᴴ)=trace D := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have b := first H ht
  have t := jump_norm _ C (diag_herm x y z) hc
  rw [diag_self,hu] at t
  change trace (Hᴴ*H) = _ at t
  rw [d,tr,t,Fintype.card_fin,specDiag,trace_diagonal,← Complex.ofReal_sum] at b
  have q := second H ht
  have m : negTwice H * negTwice H = V*(specDiag f * specDiag f)*Vᴴ := by
    rw [d,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V * specDiag f) Vᴴ,
      hv,Matrix.mul_one,Matrix.mul_assoc V]
  rw [m,tr,specDiag,diagonal_mul_diagonal,trace_diagonal,Fintype.card_fin] at q

  constructor
  · norm_num at b
    exact_mod_cast b
  · change _ = moment H
    unfold moment
    norm_num at q
    simpa only [pow_two,Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re] using congrArg Complex.re q

theorem spectral_bound (L : Mat) (V : Columns ι) (f : ι → ℝ) (hv : V*Vᴴ=1)
    (d : negTwice L = V * specDiag f * Vᴴ) (k : ι) (hk : ∀ i, f i ≤ f k) :
    ((f k:ℂ) • (1 : Channel) - negTwice L).PosSemidef := by
  let D := specDiag (fun i => f k - f i)
  have hd : D.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast sub_nonneg.mpr (hk i)
  have he : D = (f k : ℂ) • (1 : Matrix ι ι ℂ) - specDiag f := by
    ext i j
    by_cases e : i=j <;> simp [specDiag,D,e]
  have a := hd.mul_mul_conjTranspose_same V
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hv,
    ← d] at a
  exact a

end ThreeAudit
