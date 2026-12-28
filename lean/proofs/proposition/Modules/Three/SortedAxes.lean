import Three.FindAxes
import Mathlib.Analysis.Matrix.Spectrum
open Matrix
noncomputable section
namespace ThreeAudit

theorem sorted_diagonal (B : Mat) (hb : Bᴴ=B) :
    ∃ (U : Mat) (x y z : ℝ), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ y ≤ x ∧ z ≤ y ∧
      Uᴴ*B*U = diag3 x y z := by
  have h : B.IsHermitian := hb
  let V : Mat := h.eigenvectorUnitary
  have hv : V*Vᴴ=1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hw : Vᴴ*V=1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  let g := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
      (β:=Fin 3)
  let e : Fin 3 ≃ Fin 3 := (finCongr (Fintype.card_fin 3).symm).trans g
  let f := fun i => h.eigenvalues (e i)
  have hf : Antitone f := by
    intro i j hij
    have he (k) : f k = h.eigenvalues₀ ((finCongr (Fintype.card_fin 3).symm) k) := by
      exact congrArg h.eigenvalues₀ (g.symm_apply_apply ((finCongr (Fintype.card_fin 3).symm) k))
    rw [he,he]
    exact h.eigenvalues₀_antitone hij
  let U := V.submatrix id e
  refine ⟨U,f 0,f 1,f 2,?_,?_,hf (by decide),hf (by decide),?_⟩
  · change V.submatrix id e * Vᴴ.submatrix e id = 1
    rw [submatrix_mul_equiv,hv]
    rfl
  · change Vᴴ.submatrix e id * V.submatrix id e = 1
    rw [← submatrix_mul Vᴴ V e id e Function.bijective_id,hw,submatrix_one_equiv]
  have d : Vᴴ*B*V = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    have spec : B = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := h.spectral_theorem
    conv_lhs => rw [spec,← Matrix.mul_assoc,← Matrix.mul_assoc,hw,Matrix.one_mul,
      Matrix.mul_assoc,hw,Matrix.mul_one]
  change Vᴴ.submatrix e id * B.submatrix id id * V.submatrix id e = _
  rw [← submatrix_mul Vᴴ B e id id Function.bijective_id,
    ← submatrix_mul _ V e id e Function.bijective_id,d,submatrix_diagonal _ e e.injective]
  unfold diag3
  congr 1
  funext i
  fin_cases i <;> rfl

theorem diag_zero_mid (x y z : ℝ) (hs : x+y+z=0) (a : y ≤ x) (b : z ≤ y)
    (h : (diag3 x y z).det=0) : y=0 := by
  simp [diag3,Matrix.det_diagonal,Fin.prod_univ_three] at h
  rcases h with (h|h)|h <;> linarith

end ThreeAudit
