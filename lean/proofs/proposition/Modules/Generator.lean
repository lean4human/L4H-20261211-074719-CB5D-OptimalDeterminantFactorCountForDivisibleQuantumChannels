import AdditiveCompound
import TraceMoments

open NormedSpace
open scoped Matrix ComplexOrder

namespace CB5D

open MomentAudit (lr lr_entry negTwice)

private theorem matrixUnit_eq_single {d : ℕ} (v : Index d) :
    matrixUnit v = Matrix.single v.1 v.2 (1 : ℂ) := by
  ext i j
  simp [matrixUnit, Matrix.single, Prod.ext_iff, eq_comm]

private theorem lr_action {d : ℕ} (A B : SmallMatrix d) (u v : Index d) :
    (A * matrixUnit v * B) u.1 u.2 = lr A B u v := by
  have row (i : Fin d) : (matrixUnit v * B) i u.2 = if i = v.1 then B v.2 u.2 else 0 := by
    rw [matrixUnit_eq_single]
    split_ifs with h
    · subst i
      simp
    · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ h _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rcases u with ⟨i, j⟩
  rcases v with ⟨a, b⟩
  simp [row, mul_ite, lr_entry]

private def hamiltonian {d : ℕ} (H : SmallMatrix d) : Channel d :=
  Complex.I • (lr 1 H - lr H 1)

private noncomputable def dissipator {d : ℕ} (L : SmallMatrix d) : Channel d :=
  lr L Lᴴ - (1 / 2 : ℂ) • (lr (Lᴴ * L) 1 + lr 1 (Lᴴ * L))

private theorem generator_sum {d m : ℕ} {G : Channel d} {H : SmallMatrix d}
    {jumps : Fin m → SmallMatrix d}
    (h : ∀ u v : Index d,
      let X := matrixUnit v
      G u v = Complex.I * (X * H - H * X) u.1 u.2 +
        ∑ t, let L := jumps t
             let Q := Lᴴ * L
             (L * X * Lᴴ) u.1 u.2 - (Q * X + X * Q) u.1 u.2 / 2) :
    G = hamiltonian H + ∑ t, dissipator (jumps t) := by
  ext u v
  rw [h]
  dsimp only
  have left (L : SmallMatrix d) : (L * matrixUnit v) u.1 u.2 = lr L 1 u v := by
    simpa only [Matrix.mul_one] using lr_action L 1 u v
  have right (L : SmallMatrix d) : (matrixUnit v * L) u.1 u.2 = lr 1 L u v := by
    simpa only [Matrix.one_mul] using lr_action 1 L u v
  simp only [hamiltonian, dissipator, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, smul_eq_mul, lr_action, left, right, div_eq_mul_inv, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem lr_adjoint {d : ℕ} (A B : SmallMatrix d) : (lr A B)ᴴ = lr Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.conjTranspose_apply, lr_entry, star_mul, mul_comm]

private theorem hamiltonian_cancel {d : ℕ} {H : SmallMatrix d} (hH : Hᴴ = H) :
    hamiltonian H + (hamiltonian H)ᴴ = 0 := by
  simp only [hamiltonian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    lr_adjoint, hH, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]
  abel

private theorem dissipator_symm {d : ℕ} (L : SmallMatrix d) :
    dissipator L + (dissipator L)ᴴ = -negTwice L := by
  simp only [dissipator, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    lr_adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    star_div₀, star_one, star_ofNat, negTwice]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem generator_hermitian_part {d : ℕ} {G : Channel d} (hG : IsGenerator G) :
    ∃ m : ℕ, ∃ jumps : Fin m → SmallMatrix d,
      G + Gᴴ = -∑ t, negTwice (jumps t) := by
  obtain ⟨H, hH, m, jumps, h⟩ := hG
  refine ⟨m, jumps, ?_⟩
  rw [generator_sum h, Matrix.conjTranspose_add, Matrix.conjTranspose_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  simp only [hamiltonian_cancel hH, dissipator_symm, zero_add, Finset.sum_neg_distrib]

open scoped Matrix.Norms.Operator in
private theorem reindex_exp {d : ℕ} (e : Index d ≃ Fin (d * d)) (G : Channel d) :
    Matrix.reindex e e (exp G) = exp (Matrix.reindex e e G) := by
  let F := Matrix.reindexRingEquiv ℂ e
  have hc : Continuous F := continuous_id.matrix_submatrix e.symm e.symm
  with_unfolding_all exact NormedSpace.map_exp F hc G

theorem admissible_of_jump_compounds {d k : ℕ} (hk : k < d * d)
    (hj : ∀ (e : Fin (d * d) ≃ Index d) (L : SmallMatrix d),
      (additiveCompound (d * d - k) (Matrix.reindex e.symm e.symm (negTwice L))).PosSemidef) :
    IsAdmissible d k := by
  apply admissible_of_compound_exponentials hk
  intro e E hE
  obtain ⟨G, hG, rfl⟩ := generatorExponential_iff.mp hE
  rw [reindex_exp]
  apply compound_exp_contraction
  obtain ⟨m, jumps, hpart⟩ := generator_hermitian_part hG
  let F := Matrix.reindexRingEquiv ℂ e.symm
  change (-(additiveCompound (d * d - k) (F G + F Gᴴ))).PosSemidef
  rw [← map_add, hpart, map_neg, map_neg, neg_neg, map_sum, map_sum]
  exact Matrix.posSemidef_sum _ fun i _ => hj e (jumps i)

theorem negTwice_scalar_shift {d : ℕ} (L : SmallMatrix d) (c : ℂ) :
    negTwice (L - c • 1) = negTwice L := by
  have hq : (L - c • 1)ᴴ * (L - c • 1) =
      Lᴴ * L - c • Lᴴ - star c • L + (star c * c) • 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    rw [mul_comm c (star c)]
    abel
  unfold negTwice
  rw [hq]
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.add_apply, Matrix.sub_apply, lr_entry, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem negTwice_isHermitian {d : ℕ} (L : SmallMatrix d) : (negTwice L).IsHermitian := by
  show (negTwice L)ᴴ = negTwice L
  simp only [negTwice, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, lr_adjoint,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  abel

theorem endpoint_admissible_of_traceless_jump_spectra {d : ℕ} (hd : 0 < d)
    (hj : ∀ (e : Fin (d * d) ≃ Index d) (L : SmallMatrix d), L.trace = 0 →
      ∃ U : Matrix (Fin (d * d)) (Fin (d * d)) ℂ, ∃ a : Fin (d * d) → ℝ,
        U * Uᴴ = 1 ∧ Matrix.reindex e.symm e.symm (negTwice L) =
          U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ ∧
        ∀ s : Set.powersetCard (Fin (d * d)) (d * d - (2 * d - 2)), 0 ≤ ∑ i ∈ s.val, a i) :
    IsAdmissible d (2 * d - 2) := by
  have hk : 2 * d - 2 < d * d := by
    by_cases h : d = 1
    · subst d
      decide
    · have hm := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
      omega
  apply admissible_of_jump_compounds hk
  intro e L
  let c := L.trace / (d : ℂ)
  have htrace : (L - c • 1).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show c * (d : ℂ) = L.trace from div_mul_cancel₀ _ hd0, sub_self]
  obtain ⟨U, a, hU, hs, hp⟩ := hj e (L - c • 1) htrace
  rw [negTwice_scalar_shift] at hs
  exact additiveCompound_pos_of_spectrum _ _ U a hU hs hp

end CB5D
