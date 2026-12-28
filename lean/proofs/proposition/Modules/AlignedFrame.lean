import PlaneFrame
import SingularPair

open scoped Matrix ComplexInnerProductSpace

namespace CB5D

private noncomputable def basisColumns {ι : Type*} [Fintype ι] {d : ℕ}
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin d))) : Matrix (Fin d) ι ℂ :=
  fun i j => b j i

private theorem basisColumns_iso {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin d))) :
    (basisColumns b)ᴴ * basisColumns b = 1 := by
  ext i j
  rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisColumns, dotProduct, Pi.star_apply, mul_comm]

private theorem basisColumns_single {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin d))) (j : ι) :
    basisColumns b *ᵥ Pi.single j 1 = ⇑(b j) := by
  rw [Matrix.mulVec_single_one]
  rfl

theorem exists_aligned_singular_frame {d m : ℕ} (hd : d = 2+m) (L : SmallMatrix d) (hL : L ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ ∃ U V : Matrix (Fin d) (Fin 2 ⊕ Fin m) ℂ,
      Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ Vᴴ*V=1 ∧ V*Vᴴ=1 ∧
      (∀ i j, U i (Sum.inr j) = V i (Sum.inr j)) ∧
      (let e : (Fin 2 ⊕ Fin m) → ℂ := Pi.single (Sum.inl 0) 1
       let R := Uᴴ*L*V
       R *ᵥ e = Real.sqrt p • e ∧ Rᴴ *ᵥ e = Real.sqrt p • e) ∧
      ∀ x : Fin d → ℂ, ∑ i, ‖(Lᴴ *ᵥ x) i‖^2 ≤ p*(∑ i, ‖x i‖^2) := by
  classical
  obtain ⟨p, hp, u, v, hu, hv, huv, hvu, hbound⟩ := exists_dominant_singular_pair (by omega) L hL
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = 2+m := by simpa using hd
  obtain ⟨a, b, ha, hb, hcommon⟩ := exists_singular_plane_bases hdim u v hu hv
  let U := basisColumns a
  let V := basisColumns b
  have hU := basisColumns_iso a
  have hV := basisColumns_iso b
  let equiv : Fin d ≃ Fin 2 ⊕ Fin m := Fintype.equivOfCardEq (by simp [hd])
  have hU' : U*Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv equiv).2 hU
  have hV' : V*Vᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv equiv).2 hV
  refine ⟨p, hp, U, V, hU, hU', hV, hV', ?_, ?_, hbound⟩
  · intro i j
    exact congrArg (fun x : EuclideanSpace ℂ (Fin d) => x i) (hcommon j)
  let e : (Fin 2 ⊕ Fin m) → ℂ := Pi.single (Sum.inl 0) 1
  have hUe : U *ᵥ e = ⇑u := (basisColumns_single a _).trans (congrArg (fun x : EuclideanSpace ℂ (Fin d) => ⇑x) ha)
  have hVe : V *ᵥ e = ⇑v := (basisColumns_single b _).trans (congrArg (fun x : EuclideanSpace ℂ (Fin d) => ⇑x) hb)
  have hUa : Uᴴ *ᵥ ⇑u = e := by rw [← hUe, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hVa : Vᴴ *ᵥ ⇑v = e := by rw [← hVe, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  change (Uᴴ*L*V) *ᵥ e = Real.sqrt p • e ∧ (Uᴴ*L*V)ᴴ *ᵥ e = Real.sqrt p • e
  constructor
  · rw [← Matrix.mulVec_mulVec, hVe, ← Matrix.mulVec_mulVec, huv, Matrix.mulVec_smul, hUa]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUe, hvu, Matrix.mulVec_smul, hVa]

end CB5D
