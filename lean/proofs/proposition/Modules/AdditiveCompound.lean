import Transfer

open Set
open NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexOrder

namespace CB5D

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private noncomputable def entryCLM {α : Type*} [Fintype α] (i j : α) :
    Matrix α α ℂ →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

private theorem differentiable_compound (k : ℕ) : Differentiable ℝ (compound (ι := ι) k) := by
  classical
  let E : (powersetCard ι k → powersetCard ι k → ℂ) ≃L[ℝ]
      Matrix (powersetCard ι k) (powersetCard ι k) ℂ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h (s t : powersetCard ι k) : Differentiable ℝ (fun A : Matrix ι ι ℂ => compound k A s t) := by
    simp only [compound_apply, Matrix.det_apply', Matrix.submatrix_apply]
    apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.const_mul
    intro A
    exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ =>
      (entryCLM (powersetCard.ofFinEmbEquiv.symm s (σ i))
        (powersetCard.ofFinEmbEquiv.symm t i)).hasFDerivAt (x := A))).differentiableAt
  have hPi := differentiable_pi.mpr fun s => differentiable_pi.mpr (h s)
  exact E.differentiable.comp hPi

noncomputable def additiveCompound (k : ℕ) :
    Matrix ι ι ℂ →L[ℝ] Matrix (powersetCard ι k) (powersetCard ι k) ℂ :=
  fderiv ℝ (compound k) 1

theorem hasDerivAt_compound_line (k : ℕ) (A : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ => compound k (1 + t • A)) (additiveCompound k A) 0 := by
  have hl : HasDerivAt (fun t : ℝ => 1 + t • A) A 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add 1
    simp only [one_smul] at h
    with_unfolding_all exact h
  have hf := ((differentiable_compound k) (1 : Matrix ι ι ℂ)).hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq 0 hl (by simp)

private noncomputable def adjointCLM {α : Type*} [Fintype α] :
    Matrix α α ℂ →L[ℝ] Matrix α α ℂ :=
  (Matrix.conjTransposeLinearEquiv α α ℝ ℂ).toLinearMap.toContinuousLinearMap

theorem additiveCompound_adjoint (k : ℕ) (A : Matrix ι ι ℂ) :
    additiveCompound k Aᴴ = (additiveCompound k A)ᴴ := by
  classical
  have h := adjointCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_compound_line k A)
  change HasDerivAt (fun t : ℝ => (compound k (1 + t • A))ᴴ) (additiveCompound k A)ᴴ 0 at h
  simp only [← compound_adjoint, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial] at h
  exact (hasDerivAt_compound_line k Aᴴ).unique h

theorem additiveCompound_diagonal (k : ℕ) (a : ι → ℂ) :
    additiveCompound k (Matrix.diagonal a) =
      Matrix.diagonal (fun s : powersetCard ι k => ∑ i ∈ s.val, a i) := by
  classical
  ext s t
  have h := (entryCLM s t).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_compound_line k (Matrix.diagonal a))
  change HasDerivAt (fun x : ℝ => compound k (1 + x • Matrix.diagonal a) s t)
    (additiveCompound k (Matrix.diagonal a) s t) 0 at h
  have line (x : ℝ) : 1 + x • Matrix.diagonal a = Matrix.diagonal (fun i => 1 + x • a i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [line, compound_diagonal] at h
  by_cases hst : s = t
  · subst t
    simp only [Matrix.diagonal_apply_eq] at h ⊢
    have hi (i : ι) : HasDerivAt (fun x : ℝ => (1 : ℂ) + x • a i) (a i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (a i)).const_add 1
    have hp := (HasDerivAt.fun_finsetProd (u := s.val) (fun i _ => hi i))
    simp only [zero_smul, add_zero, Finset.prod_const_one, one_smul] at hp
    exact h.unique hp
  · simp only [Matrix.diagonal_apply_ne _ hst] at h ⊢
    exact h.unique (hasDerivAt_const 0 0)

theorem additiveCompound_conjugate (k : ℕ) (U A : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) :
    additiveCompound k (U * A * Uᴴ) = compound k U * additiveCompound k A * (compound k U)ᴴ := by
  classical
  have h := ((hasDerivAt_compound_line k A).const_mul (compound k U)).mul_const (compound k Uᴴ)
  have eqCurve (t : ℝ) : 1 + t • (U * A * Uᴴ) = U * (1 + t • A) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]
  have eqCompound : (fun t : ℝ => compound k (1 + t • (U * A * Uᴴ))) =
      fun t : ℝ => compound k U * compound k (1 + t • A) * compound k Uᴴ := by
    funext t
    rw [eqCurve, compound_mul, compound_mul]
  rw [← eqCompound, compound_adjoint] at h
  exact (hasDerivAt_compound_line k (U * A * Uᴴ)).unique h

private theorem hasDerivAt_compound_exp (k : ℕ) (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => compound k (exp (s • A)))
      (additiveCompound k A * compound k (exp (t • A))) t := by
  let C := fun s : ℝ => compound k (exp (s • A))
  have he : HasDerivAt (fun s : ℝ => exp (s • A)) A 0 := by
    have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, Matrix.one_mul] at h
    with_unfolding_all exact h
  have h0 : HasDerivAt C (additiveCompound k A) 0 :=
    ((differentiable_compound k) (1 : Matrix ι ι ℂ)).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have hcurve : (fun s : ℝ => C (s - t) * C t) = C := by
    funext s
    change compound k (exp ((s - t) • A)) * compound k (exp (t • A)) = compound k (exp (s • A))
    have hcom : Commute ((s - t) • A) (t • A) := ((Commute.refl A).smul_left _).smul_right _
    rw [← compound_mul, ← Matrix.exp_add_of_commute _ _ hcom, ← add_smul, sub_add_cancel]
  have ht := h0.mul_const (C t)
  rw [← sub_self t] at ht
  have h := HasDerivAt.comp_sub_const t t ht
  rw [hcurve] at h
  with_unfolding_all exact h

private noncomputable def quadCLM {α : Type*} [Fintype α] (x : α → ℂ) : Matrix α α ℂ →L[ℝ] ℝ :=
  (show Matrix α α ℂ →ₗ[ℝ] ℝ from
    { toFun := fun M => (star x ⬝ᵥ (M *ᵥ x)).re
      map_add' := by intro M N; simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := by intro c M; simp [Matrix.smul_mulVec, dotProduct_smul] }).toContinuousLinearMap

theorem compound_exp_contraction (k : ℕ) (A : Matrix ι ι ℂ)
    (hA : (-(additiveCompound k (A + Aᴴ))).PosSemidef) : IsContraction (compound k (exp A)) := by
  classical
  let C := fun t : ℝ => compound k (exp (t • A))
  let D := additiveCompound k A
  have hnegative : (-(D + Dᴴ)).PosSemidef := by
    simpa only [D, map_add, additiveCompound_adjoint] using hA
  have hgram (t : ℝ) : HasDerivAt (fun s => (C s)ᴴ * C s) ((C t)ᴴ * (D + Dᴴ) * C t) t := by
    have hC : HasDerivAt C (D * C t) t := hasDerivAt_compound_exp k A t
    have hd := adjointCLM.hasFDerivAt.comp_hasDerivAt t hC
    change HasDerivAt (fun s => (C s)ᴴ) (D * C t)ᴴ t at hd
    have hp := hd.mul hC
    have hv : (D * C t)ᴴ * C t + (C t)ᴴ * (D * C t) = (C t)ᴴ * (D + Dᴴ) * C t := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [hv] at hp
    with_unfolding_all exact hp
  have hzero : C 0 = 1 := by simp [C, compound_one]
  have hone : C 1 = compound k (exp A) := by simp [C]
  have hherm : (1 - (C 1)ᴴ * C 1).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self (C 1))
  rw [← hone]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm (fun x => ?_)
  let f := fun t : ℝ => quadCLM x ((C t)ᴴ * C t)
  have hd (t : ℝ) : HasDerivAt f (quadCLM x ((C t)ᴴ * (D + Dᴴ) * C t)) t :=
    (quadCLM x).hasFDerivAt.comp_hasDerivAt t (hgram t)
  have hmono : Antitone f := by
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have hp := (hnegative.conjTranspose_mul_mul_same (C t)).dotProduct_mulVec_nonneg x
    rw [Matrix.mul_neg, Matrix.neg_mul] at hp
    have hr := (Complex.nonneg_iff.mp hp).1
    change (star x ⬝ᵥ (((C t)ᴴ * (D + Dᴴ) * C t) *ᵥ x)).re ≤ 0
    simpa only [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, neg_nonneg] using hr
  have hle := hmono (show (0 : ℝ) ≤ 1 by norm_num)
  have hdiff : 0 ≤ quadCLM x (1 - (C 1)ᴴ * C 1) := by
    rw [map_sub]
    simpa only [f, hzero, Matrix.conjTranspose_one, Matrix.one_mul, sub_nonneg] using hle
  exact Complex.nonneg_iff.mpr ⟨hdiff, ((RCLike.conj_eq_iff_im (K := ℂ)).mp
    (hherm.star_dotProduct_mulVec_comm x x)).symm⟩

theorem additiveCompound_pos_of_spectrum (k : ℕ) (A U : Matrix ι ι ℂ) (a : ι → ℝ)
    (hU : U * Uᴴ = 1) (hA : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hs : ∀ s : powersetCard ι k, 0 ≤ ∑ i ∈ s.val, a i) : (additiveCompound k A).PosSemidef := by
  rw [hA, additiveCompound_conjugate _ _ _ hU, additiveCompound_diagonal]
  let b : powersetCard ι k → ℂ := fun s => ∑ i ∈ s.val, (a i : ℂ)
  have hb : (Matrix.diagonal b).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro s
    change 0 ≤ ∑ i ∈ s.val, (a i : ℂ)
    rw [← Complex.ofReal_sum]
    exact_mod_cast hs s
  exact hb.mul_mul_conjTranspose_same (compound k U)

end CB5D
