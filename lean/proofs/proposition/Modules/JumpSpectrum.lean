import Generator

open scoped Matrix ComplexOrder

namespace CB5D

open MomentAudit (negTwice)

theorem trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i => A i i)

theorem spectral_trace_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} {a : ι → ℝ} (hU : Uᴴ * U = 1)
    (hA : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ) :
    A.trace = (↑(∑ i, a i) : ℂ) ∧ (A * A).trace = (↑(∑ i, (a i)^2) : ℂ) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (a i : ℂ))
  change A = U * D * Uᴴ at hA
  have htrace (B : Matrix ι ι ℂ) : (U * B * Uᴴ).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  constructor
  · rw [hA, htrace, Matrix.trace_diagonal, Complex.ofReal_sum]
  · have hmul : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ := calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U D D]
    rw [hA, hmul, htrace]
    dsimp only [D]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum,
      Complex.ofReal_mul, pow_two]

theorem hermitian_scalar_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ℝ) (hx : ∀ i, hA.eigenvalues i ≤ x) :
    ((x : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : A = U * D * Uᴴ := hA.spectral_theorem
  have h : ((x : ℂ) • (1 : Matrix ι ι ℂ) - D).PosSemidef := by
    have hD : (x : ℂ) • (1 : Matrix ι ι ℂ) - D =
        Matrix.diagonal (fun i => ((x - hA.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D]
      · simp [D, hij]
    rw [hD, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hx i)
  have hp := h.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu, ← hdiag] at hp
  exact hp

theorem complementary_of_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (s : Finset ι) {n : ℝ} (htrace : ∑ i, a i = n) (hn : 0 ≤ n)
    (hbudget : (sᶜ.card : ℝ) * (∑ i, (a i)^2) ≤ n^2) : 0 ≤ ∑ i ∈ s, a i := by
  have hsq : ∑ i ∈ sᶜ, (a i)^2 ≤ ∑ i, (a i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (a i))
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := sᶜ) (f := a)
  have hle := le_of_sq_le_sq (hcauchy.trans
    ((mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)).trans hbudget)) hn
  linarith only [hle, Finset.sum_add_sum_compl s a, htrace]

theorem two_trace_square (Q : SmallMatrix 2) : (Q * Q).trace + 2 * Q.det = Q.trace ^ 2 := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem two_traceless_trace_square (L : SmallMatrix 2) (hL : L.trace = 0) :
    (L * L).trace = -2 * L.det := by
  rw [Matrix.trace_fin_two] at hL
  have hz : L 1 1 = -L 0 0 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rwa [add_comm]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hz]
  ring

private theorem dimension_two_moment (L : SmallMatrix 2) (hL : L.trace = 0) :
    (negTwice L * negTwice L).trace = 8 * ((Lᴴ * L).trace)^2 := by
  let Q := Lᴴ * L
  have hdet : Q.det = star L.det * L.det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
  have hq := two_trace_square Q
  have hl := two_traceless_trace_square L hL
  have hnorm : (Complex.normSq ((L * L).trace) : ℂ) = 4 * Q.det := by
    rw [← Complex.mul_conj, hl, hdet, map_mul]
    simp only [map_neg, map_ofNat, Complex.star_def]
    ring
  rw [MomentAudit.second L hL]
  change 2 * (Fintype.card (Fin 2) : ℂ) * (Q * Q).trace +
    4 * Q.trace ^ 2 + 2 * (Complex.normSq ((L * L).trace) : ℂ) = 8 * Q.trace ^ 2
  rw [Fintype.card_fin, hnorm]
  linear_combination 4 * hq

theorem dimension_two_admissible : IsAdmissible 2 (2 * 2 - 2) := by
  apply endpoint_admissible_of_traceless_jump_spectra (by decide)
  intro e L hL
  let A := Matrix.reindex e.symm e.symm (negTwice L)
  have hherm : A.IsHermitian := by
    show Aᴴ = A
    change Matrix.reindex e.symm e.symm (negTwice L)ᴴ = _
    rw [(negTwice_isHermitian L).eq]
  let U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := hherm.eigenvectorUnitary
  let a := hherm.eigenvalues
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hherm.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hherm.eigenvectorUnitary
  have hdiag : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ := hherm.spectral_theorem
  refine ⟨U, a, hU, hdiag, ?_⟩
  intro s
  let N := (Lᴴ * L).trace.re
  have hN : 0 ≤ N := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self L).trace_nonneg).1
  have hg := Matrix.isHermitian_conjTranspose_mul_self L
  have hN' : (↑N : ℂ) = (Lᴴ * L).trace :=
    (RCLike.conj_eq_iff_re (K := ℂ)).mp ((Matrix.trace_conjTranspose (Lᴴ * L)).symm.trans
      (congrArg Matrix.trace hg.eq))
  obtain ⟨htr, hsq⟩ := spectral_trace_moments hU' hdiag
  rw [show A.trace = (negTwice L).trace from trace_reindex e.symm _, MomentAudit.first L hL,
    Fintype.card_fin, ← hN'] at htr
  have htrace : ∑ i, a i = 4 * N := by
    norm_num at htr
    exact_mod_cast htr.symm
  have hA : (A * A).trace = (negTwice L * negTwice L).trace := by
    let R := Matrix.reindexRingEquiv ℂ e.symm
    change (R (negTwice L) * R (negTwice L)).trace = _
    rw [← map_mul]
    exact trace_reindex e.symm _
  rw [hA, dimension_two_moment L hL, ← hN'] at hsq
  have hmom : ∑ i, a i ^ 2 = 8 * N ^ 2 := by exact_mod_cast hsq.symm
  apply complementary_of_second_moment a s.val htrace (mul_nonneg (by norm_num) hN)
  have hcard : s.valᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, s.prop]
  rw [hcard, hmom]
  push_cast
  ring_nf
  exact le_rfl

end CB5D
