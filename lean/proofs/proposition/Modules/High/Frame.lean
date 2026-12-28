import High.MomentStep
import Mathlib.Data.Matrix.Block

open Matrix
noncomputable section
namespace Residual
variable {n j ι κ : Type} [Fintype n] [Fintype j] [Fintype ι] [Fintype κ]

def split (D : M κ) (R : M ι) : M (κ ⊕ ι) := fromBlocks D 0 0 R

theorem split_trace (D : M κ) (R : M ι) :
    trace (split D R) = trace D + trace R := by
  simp [trace,split,Fintype.sum_sum_type]

theorem split_mul (D C : M κ) (R E : M ι) :
    split D R * split C E = split (D*C) (R*E) := by
  simp [split,fromBlocks_multiply]

omit [Fintype ι] [Fintype κ] in
theorem split_adj (D : M κ) (R : M ι) :
    (split D R)ᴴ = split Dᴴ Rᴴ := by
  simp [split,fromBlocks_conjTranspose]

theorem split_energy (D : M κ) (R : M ι) :
    energy (split D R) = energy D + energy R := by
  simp only [energy,split_adj,split_mul,split_trace,Complex.add_re]

theorem split_pair (D C : M κ) (R E : M ι) :
    pair (split D R) (split C E) = pair D C + pair R E := by
  simp only [pair,split_adj,split_mul,split_trace]

def frame (U V : Matrix n j ℂ) (R : M j) : M n := U * R * Vᴴ

section
variable [DecidableEq j] {U V : Matrix n j ℂ}

theorem cancel_iso (h : Uᴴ*U=1) (R : M j) : Uᴴ*(U*R) = R := by
  rw [← Matrix.mul_assoc,h,Matrix.one_mul]

theorem frame_trace (h : Uᴴ*U=1) (R : M j) : trace (U*R*Uᴴ) = trace R := by
  rw [trace_mul_comm,cancel_iso h]

theorem frame_gram (hu : Uᴴ*U=1) (V : Matrix n j ℂ) (R E : M j) :
    (frame U V R)ᴴ * frame U V E = V*(Rᴴ*E)*Vᴴ := by
  unfold frame
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (V * _) (U * E) Vᴴ]
  simp only [Matrix.mul_assoc,cancel_iso hu]

theorem frame_pair (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (R E : M j) :
    pair (frame U V R) (frame U V E) = pair R E := by
  rw [pair,frame_gram hu,frame_trace hv,pair]

theorem frame_energy (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (R : M j) :
    energy (frame U V R) = energy R := by
  rw [energy,frame_gram hu,energy]
  have h (Q : M j) : V*Q*Vᴴ*(V*Q*Vᴴ) = V*(Q*Q)*Vᴴ := by
    rw [← Matrix.mul_assoc (V*Q*Vᴴ) (V*Q) Vᴴ, Matrix.mul_assoc (V*Q) Vᴴ (V*Q),
      cancel_iso hv,Matrix.mul_assoc V Q Q]
  rw [h,frame_trace hv]
end

section
variable [DecidableEq κ] [DecidableEq ι] {U V : Matrix n (κ ⊕ ι) ℂ}

theorem split_step (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (D : M κ) (E : M ι)
    (i : ι) (r s : ℂ) (hi : E i i = 0) (he : trace E = 0)
    {L F : M n} (hl : L = frame U V (split D (model i r s)))
    (hf : F = frame U V (split (0 : M κ) E)) (htr : trace (L*F) = 0)
    (h : ℝ) (hh : 0 ≤ h) :
    moments h (L+F) ≤ moments h L + (3*h*hs (model i r s)+8*hs L+4*‖trace (L*L)‖)*hs E
      + (h+6)*(hs E)^2 := by
  have hp : pair L F = 0 := by
    rw [hl,hf,frame_pair hu hv,split_pair,diagonal_pair E i r s hi he]
    simp [pair]
  have hd : hs F = hs E := by
    change (pair F F).re = (pair E E).re
    rw [hf,frame_pair hu hv,split_pair]
    simp [pair]
  apply moment_step L F E i r s h hh hi he htr hp hd
  have add : L+F = frame U V (split D (model i r s+E)) := by
    rw [hl,hf]
    simp only [frame,← Matrix.add_mul,← Matrix.mul_add,split,fromBlocks_add,add_zero]
  rw [add,hl,frame_energy hu hv,frame_energy hu hv,split_energy,split_energy]
  ring
end

end Residual
