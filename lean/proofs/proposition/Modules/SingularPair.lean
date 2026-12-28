import JumpSpectrum

open scoped Matrix ComplexOrder ComplexInnerProductSpace

namespace CB5D

private theorem vector_quadratic {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem gram_quadratic {d : ℕ} (L : SmallMatrix d) (v : Fin d → ℂ) :
    star v ⬝ᵥ ((L * Lᴴ) *ᵥ v) = star (Lᴴ *ᵥ v) ⬝ᵥ (Lᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

theorem exists_dominant_singular_pair {d : ℕ} (hd : 0 < d) (L : SmallMatrix d) (hL : L ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ ∃ u v : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      L *ᵥ ⇑v = Real.sqrt p • ⇑u ∧ Lᴴ *ᵥ ⇑u = Real.sqrt p • ⇑v ∧
      ∀ x : Fin d → ℂ, ∑ i, ‖(Lᴴ *ᵥ x) i‖^2 ≤ p*(∑ i, ‖x i‖^2) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let A := L*Lᴴ
  have hA := Matrix.isHermitian_mul_conjTranspose_self L
  have hApos := Matrix.posSemidef_self_mul_conjTranspose L
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  let p := hA.eigenvalues j
  have hmax (i : Fin d) : hA.eigenvalues i ≤ p := hj i (Finset.mem_univ _)
  have hp : 0 < p := by
    apply lt_of_le_of_ne (hApos.eigenvalues_nonneg j)
    intro h
    have hz : hA.eigenvalues = 0 := by
      funext i
      exact le_antisymm ((hmax i).trans_eq h.symm) (hApos.eigenvalues_nonneg i)
    exact hL (Matrix.self_mul_conjTranspose_eq_zero.mp (hA.eigenvalues_eq_zero_iff.mp hz))
  let u : EuclideanSpace ℂ (Fin d) := hA.eigenvectorBasis j
  let r := Real.sqrt p
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (r⁻¹ • (Lᴴ *ᵥ ⇑u))
  have hu : ‖u‖ = 1 := hA.eigenvectorBasis.norm_eq_one j
  have he : A *ᵥ ⇑u = p • ⇑u := hA.mulVec_eigenvectorBasis j
  have rpos : 0 < r := Real.sqrt_pos.mpr hp
  have hr : r*r = p := Real.mul_self_sqrt hp.le
  have huq : (star (⇑u) ⬝ᵥ ⇑u).re = 1 := by
    rw [vector_quadratic, ← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hnv : ∑ i, ‖(Lᴴ *ᵥ ⇑u) i‖^2 = p := by
    rw [← vector_quadratic, ← gram_quadratic, show (L*Lᴴ) *ᵥ ⇑u = p • ⇑u from he,
      dotProduct_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, huq, mul_one]
  have hv : ‖v‖ = 1 := by
    have h : ‖WithLp.toLp 2 (Lᴴ *ᵥ ⇑u)‖ = r := by
      rw [EuclideanSpace.norm_eq, hnv]
    change ‖r⁻¹ • WithLp.toLp 2 (Lᴴ *ᵥ ⇑u)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg rpos.le, h, inv_mul_cancel₀ rpos.ne']
  refine ⟨p, hp, u, v, hu, hv, ?_, ?_, ?_⟩
  · change L *ᵥ (r⁻¹ • (Lᴴ *ᵥ ⇑u)) = r • ⇑u
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, he, smul_smul, ← hr, ← mul_assoc, inv_mul_cancel₀ rpos.ne', one_mul]
  · change Lᴴ *ᵥ ⇑u = r • (r⁻¹ • (Lᴴ *ᵥ ⇑u))
    rw [smul_smul, mul_inv_cancel₀ rpos.ne', one_smul]
  · intro x
    have hbound := hermitian_scalar_bound hA p hmax
    have h := hbound.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, gram_quadratic] at h
    have hre := (Complex.nonneg_iff.mp h).1
    simpa only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, vector_quadratic, sub_nonneg] using hre

end CB5D
