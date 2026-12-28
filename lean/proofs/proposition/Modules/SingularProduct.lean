import Determinant

open Filter NormedSpace
open scoped Matrix Topology

namespace CB5D

theorem det_sortedSpectrum {d : ℕ} {T : Channel d} {s : Fin (d * d) → ℝ} {r : ℝ}
    (hs : IsSortedSpectrum T s) (hr : T.det = (r : ℂ)) (hr0 : 0 ≤ r) :
    r = ∏ i, s i := by
  classical
  obtain ⟨hpos, _, e, U, hU, hGram⟩ := hs
  let D : Channel d := Matrix.diagonal (fun u => (s (e.symm u) : ℂ) ^ 2)
  have hu : Uᴴ.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hU
  have hgramDet : (Tᴴ * T).det = D.det := by
    rw [hGram, Matrix.det_mul, Matrix.det_mul]
    change U.det * D.det * Uᴴ.det = D.det
    calc
      U.det * D.det * Uᴴ.det = (Uᴴ.det * U.det) * D.det := by ring
      _ = D.det := by rw [hu, one_mul]
  have hsq : (r : ℂ) ^ 2 = ((∏ i, s i : ℝ) : ℂ) ^ 2 := calc
    (r : ℂ) ^ 2 = (Tᴴ * T).det := by
      simp [Matrix.det_mul, Matrix.det_conjTranspose, hr, pow_two]
    _ = D.det := hgramDet
    _ = ((∏ i, s i : ℝ) : ℂ) ^ 2 := by
      dsimp only [D]
      rw [Matrix.det_diagonal]
      calc
        _ = ∏ i, (s i : ℂ) ^ 2 := e.symm.prod_comp (fun i => (s i : ℂ) ^ 2)
        _ = _ := by rw [Finset.prod_pow, Complex.ofReal_prod]
  have hsq' : r ^ 2 = (∏ i, s i) ^ 2 := by exact_mod_cast hsq
  have hprod : 0 ≤ ∏ i, s i := Finset.prod_nonneg fun i _ => hpos i
  exact (sq_eq_sq₀ hr0 hprod).mp hsq'

theorem det_le_prefix_of_tail {d k : ℕ} {T : Channel d} {s : Fin (d * d) → ℝ}
    (hT : IsDivisible T) (hs : IsSortedSpectrum T s)
    (htail : (Finset.univ.filter (fun i : Fin (d * d) => k ≤ i.val)).prod s ≤ 1) :
    ∃ r : ℝ, T.det = (r : ℂ) ∧ 0 ≤ r ∧
      r ≤ (Finset.univ.filter (fun i : Fin (d * d) => i.val < k)).prod s := by
  obtain ⟨r, hr, hr0⟩ := det_divisible hT
  refine ⟨r, hr, hr0, ?_⟩
  rw [det_sortedSpectrum hs hr hr0, ← Finset.prod_filter_mul_prod_filter_not _
    (fun i : Fin (d * d) => i.val < k) s]
  have hprefix : 0 ≤ (Finset.univ.filter (fun i : Fin (d * d) => i.val < k)).prod s :=
    Finset.prod_nonneg fun i _ => hs.1 i
  simp only [not_lt]
  exact (mul_le_mul_of_nonneg_left htail hprefix).trans_eq (mul_one _)

private theorem mul_comm_one (A B : SmallMatrix 1) : A * B = B * A := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private theorem generator_one_eq_zero {G : Channel 1} (hG : IsGenerator G) : G = 0 := by
  obtain ⟨H, _, m, jumps, h⟩ := hG
  ext u v
  rw [h u v]
  dsimp only
  rw [mul_comm_one (matrixUnit v) H, sub_self, Matrix.zero_apply, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro t _
  let X := matrixUnit v
  let L := jumps t
  have hjump : L * X * Lᴴ = (Lᴴ * L) * X := by
    rw [Matrix.mul_assoc, mul_comm_one X Lᴴ, ← Matrix.mul_assoc, mul_comm_one L Lᴴ]
  change (L * X * Lᴴ) u.1 u.2 - ((Lᴴ * L) * X + X * (Lᴴ * L)) u.1 u.2 / 2 = 0
  rw [hjump, mul_comm_one X (Lᴴ * L), Matrix.add_apply]
  ring

private theorem divisible_one_eq_one {T : Channel 1} (hT : IsDivisible T) : T = 1 := by
  obtain ⟨factors, hfac, hlim⟩ := divisible_approximation hT
  have hf : ∀ n, (factors n).prod = 1 := by
    intro n
    apply List.prod_eq_one
    intro E hE
    obtain ⟨G, hG, rfl⟩ := generatorExponential_iff.mp (hfac n E hE)
    rw [generator_one_eq_zero hG, exp_zero]
  exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds (Eventually.of_forall hf)

theorem dimension_one : IsGreatest {k | IsAdmissible 1 k} (2 * 1 - 2) := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro T hT s _
    refine ⟨1, ?_, zero_le_one, ?_⟩
    · simp [divisible_one_eq_one hT]
    · simp
  · intro k hk
    have h : k < 1 := hk.1
    omega

end CB5D
