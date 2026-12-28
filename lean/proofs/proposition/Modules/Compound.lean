import Mathlib

open scoped Matrix

namespace CB5D

open Set

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private noncomputable def wedgeBasis (k : ℕ) := (Pi.basisFun ℂ ι).exteriorPower k

noncomputable def compound (k : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (powersetCard ι k) (powersetCard ι k) ℂ :=
  LinearMap.toMatrix (wedgeBasis k) (wedgeBasis k) (exteriorPower.map k A.toLin')

theorem compound_apply (k : ℕ) (A : Matrix ι ι ℂ) (s t : powersetCard ι k) :
    compound k A s t =
      (A.submatrix (powersetCard.ofFinEmbEquiv.symm s) (powersetCard.ofFinEmbEquiv.symm t)).det := by
  classical
  rw [compound, LinearMap.toMatrix_apply, wedgeBasis, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply]

theorem compound_one (k : ℕ) : compound k (1 : Matrix ι ι ℂ) = 1 := by
  simp [compound, Matrix.toLin'_one, exteriorPower.map_id]

theorem compound_mul (k : ℕ) (A B : Matrix ι ι ℂ) :
    compound k (A * B) = compound k A * compound k B := by
  classical
  unfold compound
  rw [Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp (wedgeBasis k) (wedgeBasis k) (wedgeBasis k)]

theorem compound_adjoint (k : ℕ) (A : Matrix ι ι ℂ) :
    compound k Aᴴ = (compound k A)ᴴ := by
  ext s t
  rw [compound_apply, Matrix.conjTranspose_apply, compound_apply, ← Matrix.det_conjTranspose]
  rfl

theorem compound_diagonal (k : ℕ) (a : ι → ℂ) :
    compound k (Matrix.diagonal a) = Matrix.diagonal (fun s : powersetCard ι k => ∏ i ∈ s.val, a i) := by
  classical
  ext s t
  rw [compound_apply]
  by_cases h : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq]
    have hdiag : (Matrix.diagonal a).submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm s) =
        Matrix.diagonal (fun i => a (powersetCard.ofFinEmbEquiv.symm s i)) :=
      Matrix.submatrix_diagonal _ _ (powersetCard.ofFinEmbEquiv.symm s).injective
    rw [hdiag, Matrix.det_diagonal]
    apply Finset.prod_bij (fun i _ => powersetCard.ofFinEmbEquiv.symm s i)
    · intro i _
      exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
    · intro i _ j _ hij
      exact (powersetCard.ofFinEmbEquiv.symm s).injective hij
    · intro i hi
      obtain ⟨j, hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr hi
      exact ⟨j, Finset.mem_univ _, hj⟩
    · intros
      rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨x, hxs, hxt⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp h
    obtain ⟨i, rfl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hxs
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    apply Matrix.diagonal_apply_ne
    intro hij
    apply hxt
    exact (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, hij.symm⟩

theorem continuous_compound (k : ℕ) : Continuous (compound (ι := ι) k) := by
  apply continuous_matrix
  intro s t
  simp only [compound_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact continuous_id.matrix_elem _ _

end CB5D
