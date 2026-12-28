import HighSums
open Matrix Finset
open MomentAudit (negTwice)
noncomputable section
namespace CB5D

theorem dimension_high_admissible {d m : ℕ} (hd : 4 ≤ d) (hm : d = 2 + m)
    (ph : PhysicalInput d m) : IsAdmissible d (2*d-2) := by
  apply endpoint_admissible_of_traceless_jump_spectra (by omega)
  intro e L ht
  by_cases hn : L=0
  · subst L
    refine ⟨1,fun _ => 0,by simp,?_,by simp⟩
    simp [negTwice,MomentAudit.lr]
  have h := negTwice_isHermitian L
  let V : Channel d := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hv : V*Vᴴ=1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hv' : Vᴴ*V=1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have spec : negTwice L = V * diagonal (fun i => (f i:ℂ)) * Vᴴ := h.spectral_theorem
  refine ⟨V.submatrix e e,f ∘ e,?_,?_,?_⟩
  · change V.submatrix e e * Vᴴ.submatrix e e = _
    rw [submatrix_mul_equiv,hv,submatrix_one_equiv]
  · change (negTwice L).submatrix e e = V.submatrix e e *
      diagonal ((fun i => (f i:ℂ)) ∘ e) * Vᴴ.submatrix e e
    rw [← submatrix_diagonal _ e e.injective,submatrix_mul_equiv,submatrix_mul_equiv,spec]
  intro s
  have c : (s.val.map e.toEmbedding).card = d*d-(2*d-2) := by rw [card_map,s.prop]
  have r := HighAudit.high_sums hd hm ph L ht hn V f hv' hv spec (s.val.map e.toEmbedding) c
  rw [sum_map] at r
  exact r

end CB5D
