import Three.PhaseEndpoint
import ThreePlane

open Matrix Finset MomentAudit
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace ThreeAudit

theorem concrete_plane : PlaneEstimate := by
  intro x y z C hC l hl
  have t : conj (C 0 2) = C 2 0 := congrArg (fun D : Mat => D 2 0) hC
  have e : edge C 0 2 = 2*Complex.normSq (C 0 2) := by
    rw [edge,← t,Complex.normSq_conj,two_mul]
  rw [e]
  exact CB5D.three_plane_bound x y z C hC l hl

theorem all_five (L : Mat) (ht : trace L=0) (hn : L≠0)
    (V : Channel) (f : Pair → ℝ) (hv : V*Vᴴ=1) (hv' : Vᴴ*V=1)
    (d : negTwice L = V * specDiag f * Vᴴ)
    (s : Finset Pair) (n : s.card=5) : 0 ≤ ∑ i ∈ s, f i := by
  obtain ⟨k,_,a⟩ := exists_max_image univ f univ_nonempty
  have hk : ∀ i, f i ≤ f k := fun i => a i (mem_univ _)
  have t := any_four f k hk (with_maximum concrete_plane L ht hn V f hv hv' d k hk)
    sᶜ (by rw [card_compl,n]; decide)
  rwa [compl_compl] at t

theorem spectral_three (e : Fin (3*3) ≃ Pair) (L : Mat) (ht : trace L=0) :
    ∃ U : Matrix (Fin (3*3)) (Fin (3*3)) ℂ, ∃ a : Fin (3*3) → ℝ,
      U * Uᴴ = 1 ∧ reindex e.symm e.symm (negTwice L) =
        U * diagonal (fun i => (a i : ℂ)) * Uᴴ ∧
      ∀ s : Set.powersetCard (Fin (3*3)) (3*3-(2*3-2)), 0 ≤ ∑ i ∈ s.val, a i := by
  by_cases hn : L=0
  · subst L
    refine ⟨1,fun _ => 0,by simp,?_,by simp⟩
    simp [negTwice,lr]
  have h := CB5D.negTwice_isHermitian L
  let V : Channel := h.eigenvectorUnitary
  let f := h.eigenvalues
  have hv : V*Vᴴ=1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hv' : Vᴴ*V=1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have d : negTwice L = V * specDiag f * Vᴴ := h.spectral_theorem
  refine ⟨V.submatrix e e, f ∘ e, ?_, ?_, ?_⟩
  · change V.submatrix e e * Vᴴ.submatrix e e = _
    rw [submatrix_mul_equiv,hv,submatrix_one_equiv]
  · change (negTwice L).submatrix e e = V.submatrix e e *
      diagonal ((fun i => (f i : ℂ)) ∘ e) * Vᴴ.submatrix e e
    rw [← submatrix_diagonal _ e e.injective,submatrix_mul_equiv,submatrix_mul_equiv,d]
    rfl
  intro s
  have c : (s.val.map e.toEmbedding).card = 5 := by rw [card_map,s.prop]
  have r := all_five L ht hn V f hv hv' d (s.val.map e.toEmbedding) c
  rw [sum_map] at r
  exact r

end ThreeAudit

namespace CB5D
theorem dimension_three_admissible : IsAdmissible 3 (2*3-2) :=
  endpoint_admissible_of_traceless_jump_spectra (by decide) ThreeAudit.spectral_three

end CB5D
