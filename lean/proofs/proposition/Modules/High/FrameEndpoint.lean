import High.Outer
open Matrix Finset
noncomputable section
namespace Residual
variable {n ι κ α : Type} [Fintype n] [Fintype ι] [Fintype κ] [Fintype α]
theorem energy_cap (A : M n) : energy A ≤ (hs A)^2 := by
  have h := two_swaps A A
  rw [pair_diag,Complex.normSq_ofReal] at h
  have eq : hs (A*Aᴴ) = energy A := by
    unfold hs energy
    rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc A Aᴴ (A*Aᴴ),
      trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  have e : hs (Aᴴ*A) = energy A := by
    unfold hs energy
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  linarith only [h,e,eq]

theorem energy_top (A : M n) {p : ℝ}
    (top : ∀ x : n → ℂ, ∑ i, ‖(Aᴴ *ᵥ x) i‖^2 ≤ p*(∑ i, ‖x i‖^2)) :
    energy A ≤ p*hs A := by
  have h : hs (Aᴴ*A) = energy A := by
    unfold hs energy; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← h,hs_sum,hs_sum,sum_comm,sum_comm (s:=univ) (t:=univ)
    (f:=fun i j => ‖A i j‖^2),Finset.mul_sum]
  exact sum_le_sum fun j _ => top (fun i => A i j)

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
    {P Q : Matrix n (κ ⊕ ι) ℂ}

theorem frame_endpoint (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) (D : M κ) (E : M ι)
    (i : ι) (r s : ℂ) (hi : E i i = 0) (he : trace E = 0)
    {L F : M n} (hl : L = frame P Q (split D (model i r s)))
    (hf : F = frame P Q (split (0 : M κ) E)) (htr : trace (L*F) = 0)
    (top : ∀ x : n → ℂ, ∑ j, ‖((L+F)ᴴ *ᵥ x) j‖^2 ≤ hs D*(∑ j, ‖x j‖^2))
    {h m T Z U X : ℝ} (hdim : h=8 ∨ 10 ≤ h) (hh : h = 2*m+4)
    (hb : (m+2)*hs L = (m+2)*T + m*X)
    (ht0 : 0 ≤ T) (hx : 0 ≤ X) (hu0 : 0 ≤ U) (htu : Z+U ≤ T)
    (hu : U^2+2*T*U=T^2-Z^2)
    (ht : ‖trace (L*L)‖ ≤ Z+hs L-T)
    (hmom : moments h L-(2*T+U)^2 ≤ 2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2)
    (f : α → ℝ) (a : Finset α) (k : α) (hk : k ∈ a) (card : (a.card:ℝ)=h-2)
    (tr : ∑ j, f j = h*hs (L+F)) (sq : ∑ j, f j^2 ≤ moments h (L+F))
    (hcomp : 2*T+U ≤ f k) : 0 ≤ ∑ j ∈ aᶜ, f j := by
  have hm : 1 ≤ m := by rcases hdim with l|l <;> linarith
  let R := model i r s+E
  have add : L+F = frame P Q (split D R) := by
    rw [hl,hf]
    simp only [frame,← Matrix.add_mul,← Matrix.mul_add,split,fromBlocks_add,add_zero,R]
  have mass : hs (L+F) = hs D + hs R := by rw [add,frame_mass hp hq]
  have p : hs D ≤ hs (L+F) := by linarith only [mass,hs_pos R]
  have sep : energy (L+F) ≤ (hs D)^2 + (hs (L+F) - hs D)^2 := by
    rw [mass,add_sub_cancel_left,add,frame_energy hp hq,split_energy]
    exact add_le_add (energy_cap D) (energy_cap R)
  apply spectrum (L+F) f a k hk hdim card tr sq p (energy_top _ top) sep
  intro range
  exact witness_bound hp hq D E i r s hi he hl hf htr hm hh hb ht0 hx hu0 htu hu ht hmom
    range hcomp

end Residual
