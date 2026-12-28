import Frozen

open Filter
open NormedSpace
open scoped Matrix Topology

namespace CB5D

private noncomputable def generatorAction {d m : ℕ} (H : SmallMatrix d)
    (jumps : Fin m → SmallMatrix d) (X : SmallMatrix d) : SmallMatrix d :=
  Complex.I • (X * H - H * X) +
    ∑ t, let L := jumps t
         let Q := Lᴴ * L
         L * X * Lᴴ - (1 / 2 : ℂ) • (Q * X + X * Q)

private theorem generatorAction_entry {d m : ℕ} (H : SmallMatrix d)
    (jumps : Fin m → SmallMatrix d) (X : SmallMatrix d) (i j : Fin d) :
    generatorAction H jumps X i j = Complex.I * (X * H - H * X) i j +
      ∑ t, let L := jumps t
           let Q := Lᴴ * L
           (L * X * Lᴴ) i j - (Q * X + X * Q) i j / 2 := by
  simp only [generatorAction, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem generatorAction_adjoint {d m : ℕ} {H : SmallMatrix d}
    (hH : Hᴴ = H) (jumps : Fin m → SmallMatrix d) (X : SmallMatrix d) :
    (generatorAction H jumps X)ᴴ = generatorAction H jumps Xᴴ := by
  simp only [generatorAction, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_conjTranspose, hH, Complex.star_def, Complex.conj_I,
    map_div₀, map_one, map_ofNat, neg_smul, smul_sub, Matrix.mul_assoc]
  congr 1
  · abel
  · apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (Xᴴ * ((jumps i)ᴴ * jumps i))]

private abbrev swap {d : ℕ} : Index d ≃ Index d := Equiv.prodComm _ _

private theorem matrixUnit_adjoint {d : ℕ} (v : Index d) :
    (matrixUnit v)ᴴ = matrixUnit (swap v) := by
  ext i j
  change star (if (j, i) = v then (1 : ℂ) else 0) =
    if (i, j) = v.swap then 1 else 0
  simp [Prod.ext_iff, and_comm]

private def conjugateSwap (d : ℕ) : Channel d →+* Channel d :=
  (Matrix.reindexRingEquiv ℂ (swap (d := d))).toRingHom.comp (starRingEnd ℂ).mapMatrix

private theorem conjugateSwap_apply {d : ℕ} (A : Channel d) (u v : Index d) :
    conjugateSwap d A u v = star (A (swap u) (swap v)) := rfl

private theorem generator_fixed {d : ℕ} {G : Channel d} (hG : IsGenerator G) :
    conjugateSwap d G = G := by
  obtain ⟨H, hH, m, jumps, h⟩ := hG
  have entry (u v : Index d) : G u v = generatorAction H jumps (matrixUnit v) u.1 u.2 :=
    (h u v).trans (generatorAction_entry _ _ _ _ _).symm
  ext u v
  rw [conjugateSwap_apply, entry (swap u) (swap v), entry u v]
  change (generatorAction H jumps (matrixUnit (swap v)))ᴴ u.1 u.2 = _
  rw [generatorAction_adjoint hH, matrixUnit_adjoint]
  rfl

private theorem det_fixed {d : ℕ} {A : Channel d} (hA : conjugateSwap d A = A) :
    ∃ r : ℝ, A.det = (r : ℂ) := by
  apply RCLike.conj_eq_iff_real.mp
  have h := congrArg Matrix.det hA
  change (Matrix.reindex swap swap ((starRingEnd ℂ).mapMatrix A)).det = A.det at h
  rw [Matrix.det_reindex_self, ← RingHom.map_det] at h
  exact h

theorem hasSum_exp_entry {d : ℕ} (G : Channel d) (u v : Index d) :
    HasSum (fun n : ℕ => (G ^ n) u v / (Nat.factorial n : ℂ)) (exp G u v) := by
  have hs : HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • G ^ n) (exp G) := by
    open scoped Matrix.Norms.Operator in
    with_unfolding_all exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G
  have hentry : Continuous (Matrix.entryAddMonoidHom ℂ u v : Channel d → ℂ) := by
    change Continuous (fun A : Channel d => A u v)
    exact continuous_id.matrix_elem u v
  have h := hs.map (Matrix.entryAddMonoidHom ℂ u v) hentry
  change HasSum (fun n : ℕ => (((Nat.factorial n : ℂ)⁻¹) • G ^ n) u v) (exp G u v) at h
  simpa only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

private theorem exp_fixed {d : ℕ} {A : Channel d} (hA : conjugateSwap d A = A) :
    conjugateSwap d (exp A) = exp A := by
  ext u v
  rw [conjugateSwap_apply]
  have hpow (n : ℕ) : star ((A ^ n) (swap u) (swap v)) = (A ^ n) u v := by
    rw [← conjugateSwap_apply, map_pow, hA]
  have h := (RCLike.hasSum_conj' ℂ).mpr (hasSum_exp_entry A (swap u) (swap v))
  change HasSum (fun n : ℕ => star ((A ^ n) (swap u) (swap v) / (Nat.factorial n : ℂ)))
    (star (exp A (swap u) (swap v))) at h
  simp only [star_div₀, star_natCast, hpow] at h
  exact h.unique (hasSum_exp_entry A u v)

theorem generatorExponential_iff {d : ℕ} {E : Channel d} :
    IsGeneratorExponential E ↔ ∃ G : Channel d, IsGenerator G ∧ E = exp G := by
  constructor
  · rintro ⟨G, hG, h⟩
    exact ⟨G, hG, Matrix.ext fun u v => (h u v).unique (hasSum_exp_entry G u v)⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, hG, hasSum_exp_entry G⟩

theorem det_generatorExponential {d : ℕ} {E : Channel d} (hE : IsGeneratorExponential E) :
    ∃ r : ℝ, E.det = (r : ℂ) ∧ 0 ≤ r := by
  obtain ⟨G, hG, rfl⟩ := generatorExponential_iff.mp hE
  let half : Channel d := (1 / 2 : ℂ) • G
  have hhalf : conjugateSwap d half = half := by
    ext u v
    have h := congrArg (fun A : Channel d => A u v) (generator_fixed hG)
    simp only [conjugateSwap_apply] at h
    change (starRingEnd ℂ) ((1 / 2 : ℂ) * G (swap u) (swap v)) = (1 / 2 : ℂ) * G u v
    rw [map_mul]
    change (starRingEnd ℂ) (1 / 2) * star (G (swap u) (swap v)) = (1 / 2 : ℂ) * G u v
    rw [h]
    simp only [map_div₀, map_one, map_ofNat]
  have hsum : half + half = G := by
    ext u v
    simp [half, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := det_fixed (exp_fixed hhalf)
  refine ⟨r ^ 2, ?_, sq_nonneg r⟩
  rw [← hsum, Matrix.exp_add_of_commute _ _ (Commute.refl half), Matrix.det_mul, hr]
  push_cast
  ring

private theorem det_factors {d : ℕ} (factors : List (Channel d))
    (hf : ∀ E ∈ factors, IsGeneratorExponential E) :
    ∃ r : ℝ, factors.prod.det = (r : ℂ) ∧ 0 ≤ r := by
  induction factors with
  | nil => exact ⟨1, by simp, zero_le_one⟩
  | cons E rest ih =>
      obtain ⟨r, hr, hr0⟩ := det_generatorExponential (hf E (by simp))
      obtain ⟨s, hs, hs0⟩ := ih (fun F hF => hf F (List.mem_cons_of_mem E hF))
      exact ⟨r * s, by simp [List.prod_cons, Matrix.det_mul, hr, hs], mul_nonneg hr0 hs0⟩

theorem divisible_approximation {d : ℕ} {T : Channel d} (hT : IsDivisible T) :
    ∃ factors : ℕ → List (Channel d),
      (∀ n E, E ∈ factors n → IsGeneratorExponential E) ∧
      Tendsto (fun n => (factors n).prod) atTop (𝓝 T) := by
  classical
  choose factors hfac herr using fun n : ℕ =>
    hT (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨factors, hfac, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => herr n i j)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem det_divisible {d : ℕ} {T : Channel d} (hT : IsDivisible T) :
    ∃ r : ℝ, T.det = (r : ℂ) ∧ 0 ≤ r := by
  obtain ⟨factors, hfac, hlim⟩ := divisible_approximation hT
  have hcont : Continuous (Matrix.det : Channel d → ℂ) := continuous_id.matrix_det
  have hdet := hcont.continuousAt.tendsto.comp hlim
  have nonneg : 0 ≤ T.det.re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hdet)
    exact Eventually.of_forall fun n => by
      obtain ⟨r, hr, hr0⟩ := det_factors (factors n) (hfac n)
      simpa [hr] using hr0
  have real : T.det.im = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (Complex.continuous_im.continuousAt.tendsto.comp hdet) tendsto_const_nhds
    exact Eventually.of_forall fun n => by
      obtain ⟨r, hr, _⟩ := det_factors (factors n) (hfac n)
      simp [hr]
  exact ⟨T.det.re, (by simpa [real] using (Complex.re_add_im T.det).symm), nonneg⟩

end CB5D
