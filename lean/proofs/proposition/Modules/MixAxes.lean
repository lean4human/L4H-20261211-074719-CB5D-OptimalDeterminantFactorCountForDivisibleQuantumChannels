import Mathlib
open Matrix
noncomputable section
namespace HighAudit
abbrev Block (m : ℕ) := Fin 2 ⊕ Fin m
abbrev Axes (d m : ℕ) := Matrix (Fin d) (Block m) ℂ
abbrev Square (ι : Type) := Matrix ι ι ℂ

variable {d m : ℕ} {U V : Axes d m}
def base (A : Square (Block m)) (s : ℂ) : Square (Block m) :=
  fromBlocks A.toBlocks₁₁ 0 0 (s • (1 : Square (Fin m)))

theorem relative (u : Uᴴ*U=1) (v : Vᴴ*V=1)
    (c : ∀ i j, U i (.inr j)=V i (.inr j)) :
    Uᴴ*V = fromBlocks (Uᴴ*V).toBlocks₁₁ 0 0 (1 : Square (Fin m)) := by
  have row (j : Fin m) (k : Block m) :
      (Uᴴ*V) (.inr j) k = (1 : Square (Block m)) (.inr j) k := by
    rw [← v]
    simp only [mul_apply,conjTranspose_apply,c]
  have col (j : Fin m) (k : Block m) :
      (Uᴴ*V) k (.inr j) = (1 : Square (Block m)) k (.inr j) := by
    rw [← u]
    simp only [mul_apply,conjTranspose_apply,c]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rw [col];simp
  · rw [row];simp
  · rw [row];simp [Matrix.one_apply]

theorem action (A : Square (Block m)) (W : Square (Fin 2)) (s : ℂ) :
    let R := fromBlocks W 0 0 (1 : Square (Fin m))
    R * base A s = base (R*A) s ∧ (R*A).toBlocks₂₂=A.toBlocks₂₂ := by
  obtain ⟨B,C,D,E,rfl⟩ : ∃ B C D E, A = fromBlocks B C D E :=
    ⟨_,_,_,_,(fromBlocks_toBlocks A).symm⟩
  simp [base,fromBlocks_multiply]

theorem mixed (u : Uᴴ*U=1) (v : Vᴴ*V=1) (vr : V*Vᴴ=1)
    (c : ∀ i j, U i (.inr j)=V i (.inr j)) (L : Square (Fin d))
    (s : ℂ) :
    let A := Vᴴ*L*V
    let R := Uᴴ*L*V
    Uᴴ*(V*base A s*Vᴴ)*V = base R s ∧ R.toBlocks₂₂=A.toBlocks₂₂ := by
  have e : Uᴴ*L*V=Uᴴ*V*(Vᴴ*L*V) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ V Vᴴ,vr,Matrix.mul_one]
  have h (B : Square (Block m)) : Uᴴ*(V*B*Vᴴ)*V = Uᴴ*V*B := by
    rw [Matrix.mul_assoc Uᴴ,Matrix.mul_assoc (V*B),v,Matrix.mul_one,← Matrix.mul_assoc]
  dsimp only
  rw [h,e,relative u v c]
  exact action _ _ _

theorem comp_trace (vr : V*Vᴴ=1) (L : Square (Fin d)) (ht : trace L = 0)
    (s : ℂ) (h : trace (Vᴴ*L*V).toBlocks₁₁ + (m:ℂ)*s=0) :
    trace ((Vᴴ*L*V).toBlocks₂₂ - s • (1 : Square (Fin m))) = 0 := by
  have v : trace (Vᴴ*L*V)=0 := by
    rw [trace_mul_comm,← Matrix.mul_assoc,vr,Matrix.one_mul,ht]
  have e (A : Square (Block m)) : trace A=trace A.toBlocks₁₁+trace A.toBlocks₂₂ := by
    simp only [trace,diag_apply,Fintype.sum_sum_type,Block,toBlocks₁₁,toBlocks₂₂,of_apply]
  rw [e] at v
  rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,mul_comm s]
  linear_combination v - h

end HighAudit
