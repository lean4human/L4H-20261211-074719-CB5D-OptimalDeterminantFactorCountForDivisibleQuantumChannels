import JumpSpectrum

open scoped Matrix ComplexConjugate

namespace CB5D

open MomentAudit (negTwice)

private theorem baseline_algebra {m T a c w S N τ M : ℝ} (hm : 0 < m)
    (hw : -a*c ≤ w)
    (hS : S = (T+2*a)^2-2*(a^2+c^2+2*w)+16*a^2/m^3)
    (hN : N = T+2*(1+2/m)*a)
    (hτ : τ = 4*(c^2+(1+2/m)^2*a^2-2*(1+2/m)*w))
    (hM : M = (2*m+4)*S+4*N^2+2*τ) :
    M ≤ 8*T^2+2*m*(T+2*(1+2/m)^2*a)^2-m*(2*(1+2/m)^2*a-2*c)^2 := by
  let b := 1+2/m
  have identity : M = 8*T^2+2*m*(T+2*b^2*a)^2-m*((2*b^2*a)^2+(2*c)^2)-8*m*b^2*w := by
    rw [hM, hS, hN, hτ]
    dsimp only [b]
    field_simp
    ring
  change M ≤ 8*T^2+2*m*(T+2*b^2*a)^2-m*(2*b^2*a-2*c)^2
  rw [identity]
  nlinarith only [mul_nonneg (show 0 ≤ 8*m*b^2 by positivity) (sub_nonneg.mpr hw)]

private def blockModel (m : ℕ) (B : SmallMatrix 2) (s : ℂ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ := Matrix.fromBlocks B 0 0 (s • 1)

private theorem blockModel_trace (m : ℕ) (B : SmallMatrix 2) (s : ℂ) :
    (blockModel m B s).trace = B.trace + (m : ℂ) * s := by
  simp [blockModel, Matrix.trace, Fintype.sum_sum_type, mul_comm]

private theorem blockModel_mul (m : ℕ) (B C : SmallMatrix 2) (s t : ℂ) :
    blockModel m B s * blockModel m C t = blockModel m (B*C) (s*t) := by
  simp [blockModel, Matrix.fromBlocks_multiply, Matrix.mul_smul, smul_smul, mul_comm]

private theorem blockModel_adjoint (m : ℕ) (B : SmallMatrix 2) (s : ℂ) :
    (blockModel m B s)ᴴ = blockModel m Bᴴ (conj s) := by
  simp [blockModel, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul]

private theorem shift_det (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    (B+z • 1).det = B.det+z^2 := by
  have htr := hB
  rw [Matrix.trace_fin_two] at htr
  have hb : B 1 1 = -B 0 0 := by apply eq_neg_iff_add_eq_zero.mpr; rwa [add_comm]
  simp [Matrix.det_fin_two, Matrix.smul_apply, hb]
  ring

private theorem shift_gram_trace (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    ((B+z • 1)ᴴ*(B+z • 1)).trace = (Bᴴ*B).trace + 2 * (Complex.normSq z : ℂ) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_conjTranspose, hB, star_zero,
    zero_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.star_def]
  rw [← mul_assoc z (conj z), Complex.mul_conj]
  ring

private theorem shift_square_trace (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    ((B+z • 1)*(B+z • 1)).trace = -2 * B.det + 2*z^2 := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, hB,
    zero_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    two_traceless_trace_square B hB]
  ring

private theorem shift_gram_moments (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    let Q := (B+z • 1)ᴴ*(B+z • 1)
    let T := (Bᴴ*B).trace.re
    let a := Complex.normSq z
    let c := ‖B.det‖
    let w := (z^2 * conj B.det).re
    Q.trace = ((T+2*a : ℝ) : ℂ) ∧
      (Q*Q).trace = (((T+2*a)^2-2*(a^2+c^2+2*w) : ℝ) : ℂ) := by
  intro Q T a c w
  have htg : (↑T : ℂ) = (Bᴴ*B).trace :=
    (RCLike.conj_eq_iff_re (K := ℂ)).mp ((Matrix.trace_conjTranspose (Bᴴ * B)).symm.trans
      (congrArg Matrix.trace (Matrix.isHermitian_conjTranspose_mul_self B).eq))
  have hq : Q.trace = ((T+2*a : ℝ) : ℂ) := by
    rw [show Q.trace = _ from shift_gram_trace B hB z, ← htg]
    push_cast
    rfl
  have hdet : Q.det = ((a^2+c^2+2*w : ℝ) : ℂ) := by
    change ((B+z • 1)ᴴ*(B+z • 1)).det = _
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
      shift_det B hB, add_comm B.det, Complex.normSq_add]
    congr 1
    simp only [c, w, a, ← Complex.sq_norm, norm_pow, ← pow_mul]
  refine ⟨hq, ?_⟩
  have h := two_trace_square Q
  rw [hq, hdet] at h
  push_cast at h ⊢
  linear_combination h

noncomputable def normalComplement (m : ℕ) (B : SmallMatrix 2) (z : ℂ) :
    Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ :=
  blockModel m (B+z • 1) (-(Complex.ofReal (2/(m : ℝ))*z))

theorem normalComplement_center (m : ℕ) (B : SmallMatrix 2) (z : ℂ) :
    normalComplement m (B-z • 1) z = Matrix.fromBlocks B 0 0
      ((-(Complex.ofReal (2/(m : ℝ))*z)) • (1 : SmallMatrix m)) := by
  simp only [normalComplement, blockModel, sub_add_cancel]

private theorem model_gram_moments (m : ℕ) (hm : 0 < m) (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    let L := normalComplement m B z
    let T := (Bᴴ*B).trace.re
    let a := Complex.normSq z
    let c := ‖B.det‖
    let w := (z^2 * conj B.det).re
    (Lᴴ*L).trace = ((T+2*(1+2/(m : ℝ))*a : ℝ) : ℂ) ∧
    ((Lᴴ*L)*(Lᴴ*L)).trace =
      (((T+2*a)^2-2*(a^2+c^2+2*w)+16*a^2/(m : ℝ)^3 : ℝ) : ℂ) := by
  intro L T a c w
  let y := 2/(m : ℝ)
  let b := 1+y
  let t := -((y : ℂ)*z)
  let Q := (B+z • 1)ᴴ*(B+z • 1)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hy : (m : ℝ)*y = 2 := by unfold y; field_simp
  have hyC : (m : ℂ)*(y : ℂ) = 2 := by exact_mod_cast hy
  have hnorm : Complex.normSq t = y^2*a := by
    simp only [t, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, a, pow_two]
  have hgram : Lᴴ*L = blockModel m Q (conj t*t) := by
    change (blockModel m (B+z • 1) t)ᴴ * blockModel m (B+z • 1) t = _
    rw [blockModel_adjoint, blockModel_mul]
  have hdata : Q.trace = ((T+2*a : ℝ) : ℂ) ∧
      (Q*Q).trace = (((T+2*a)^2-2*(a^2+c^2+2*w) : ℝ) : ℂ) := shift_gram_moments B hB z
  obtain ⟨hq, hsq⟩ := hdata
  have hconj : conj t*t = ((y^2*a : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, hnorm]
  constructor
  · change (Lᴴ*L).trace = (↑(T+2*b*a) : ℂ)
    rw [hgram, blockModel_trace, hq, hconj]
    dsimp only [b]
    push_cast
    linear_combination (y : ℂ)*(a : ℂ)*hyC
  ·
    rw [hgram, blockModel_mul, blockModel_trace, hsq, hconj]
    push_cast
    dsimp only [y]
    push_cast
    field_simp
    ring

private theorem model_traces (m : ℕ) (hm : 0 < m) (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    let L := normalComplement m B z
    let a := Complex.normSq z
    let c := ‖B.det‖
    let w := (z^2 * conj B.det).re
    L.trace = 0 ∧ (L*L).trace = 2*(Complex.ofReal (1+2/(m : ℝ))*z^2-B.det) ∧
      Complex.normSq (L*L).trace = 4*(c^2+(1+2/(m : ℝ))^2*a^2-2*(1+2/(m : ℝ))*w) := by
  intro L a c w
  let y := 2/(m : ℝ)
  let b := 1+y
  let t := -((y : ℂ)*z)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hy : (m : ℝ)*y = 2 := by unfold y; field_simp
  have hyC : (m : ℂ)*(y : ℂ) = 2 := by exact_mod_cast hy
  constructor
  · change (blockModel m (B+z • 1) t).trace = 0
    rw [blockModel_trace, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hB]
    simp only [zero_add, smul_eq_mul, t]
    linear_combination -z * hyC
  have hsqTr : (L*L).trace = 2 * ((b : ℂ)*z^2-B.det) := by
    change (blockModel m (B+z • 1) t * blockModel m (B+z • 1) t).trace = _
    rw [blockModel_mul, blockModel_trace, shift_square_trace B hB]
    dsimp only [t, b]
    push_cast
    linear_combination (y : ℂ)*z^2*hyC
  refine ⟨hsqTr, ?_⟩
  change Complex.normSq (L*L).trace = 4*(c^2+b^2*a^2-2*b*w)
  rw [hsqTr, Complex.normSq_mul, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.normSq_ofNat, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Complex.sq_norm, norm_pow, c, w, a]
  ring

theorem baseline_second_moment (m : ℕ) (hm : 0 < m) (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    let L := normalComplement m B z
    let T := (Bᴴ*B).trace.re
    let X := 2*(1+2/(m : ℝ))^2*Complex.normSq z
    let Z := 2*‖B.det‖
    (negTwice L * negTwice L).trace.re ≤ 8*T^2+2*m*(T+X)^2-m*(X-Z)^2 := by
  intro L T X Z
  let b := 1+2/(m : ℝ)
  let a := Complex.normSq z
  let c := ‖B.det‖
  let w := (z^2 * conj B.det).re
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hN, hS⟩ := model_gram_moments m hm B hB z
  obtain ⟨htrace, _, hτ⟩ := model_traces m hm B hB z
  change (Lᴴ*L).trace = ((T+2*b*a : ℝ) : ℂ) at hN
  change ((Lᴴ*L)*(Lᴴ*L)).trace =
    (((T+2*a)^2-2*(a^2+c^2+2*w)+16*a^2/(m : ℝ)^3 : ℝ) : ℂ) at hS
  change L.trace = 0 at htrace
  change Complex.normSq (L*L).trace = 4*(c^2+b^2*a^2-2*b*w) at hτ
  have hw : -a*c ≤ w := by
    have hn : ‖z^2 * conj B.det‖ = a*c := by
      simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.sq_norm, a, c]
    have h := (abs_le.mp (Complex.abs_re_le_norm (z^2 * conj B.det))).1
    simpa only [hn, w, neg_mul] using h
  have hMC : (negTwice L * negTwice L).trace =
      (((2*(m : ℝ)+4)*((T+2*a)^2-2*(a^2+c^2+2*w)+16*a^2/(m : ℝ)^3) +
        4*(T+2*b*a)^2+2*(4*(c^2+b^2*a^2-2*b*w)) : ℝ) : ℂ) := by
    rw [MomentAudit.second L htrace, hS, hN, hτ, Fintype.card_sum, Fintype.card_fin]
    simp only [Fintype.card_fin]
    push_cast
    ring
  have hM := congrArg Complex.re hMC
  simp only [Complex.ofReal_re] at hM
  change (negTwice L * negTwice L).trace.re ≤ 8*T^2+2*m*(T+2*b^2*a)^2-m*(2*b^2*a-2*c)^2
  exact baseline_algebra (m := m) (T := T) (a := a) (c := c) (w := w)
    (S := (T+2*a)^2-2*(a^2+c^2+2*w)+16*a^2/(m : ℝ)^3)
    (N := T+2*b*a) (τ := 4*(c^2+b^2*a^2-2*b*w))
    (M := (negTwice L * negTwice L).trace.re) hm0 hw rfl rfl rfl hM

theorem baseline_mass_tau (m : ℕ) (hm : 0 < m) (B : SmallMatrix 2) (hB : B.trace = 0) (z : ℂ) :
    let L := normalComplement m B z
    let T := (Bᴴ*B).trace.re
    let X := 2*(1+2/(m : ℝ))^2*Complex.normSq z
    let Z := 2*‖B.det‖
    L.trace = 0 ∧ ((m : ℝ)+2)*(Lᴴ*L).trace.re = ((m : ℝ)+2)*T+m*X ∧
      ‖(L*L).trace‖ ≤ Z+(Lᴴ*L).trace.re-T := by
  let b := 1+2/(m : ℝ)
  let a := Complex.normSq z
  intro L T X Z
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨hN, _⟩ := model_gram_moments m hm B hB z
  obtain ⟨htr, hsq, _⟩ := model_traces m hm B hB z
  have hNr : (Lᴴ*L).trace.re = T+2*b*a := by
    change (Lᴴ*L).trace = ((T+2*b*a : ℝ) : ℂ) at hN
    exact (congrArg Complex.re hN).trans (Complex.ofReal_re _)
  change (L*L).trace = 2*(Complex.ofReal b*z^2-B.det) at hsq
  refine ⟨htr, ?_, ?_⟩
  · rw [hNr]
    change ((m : ℝ)+2)*(T+2*b*a) = ((m : ℝ)+2)*T+m*(2*b^2*a)
    dsimp only [b]
    field_simp
  · have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hsq, hNr, norm_mul, hn2]
    calc
      _ ≤ 2*(‖(b : ℂ)*z^2‖+‖B.det‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, norm_pow, Complex.sq_norm]
        change 2*(b*a+‖B.det‖) = 2*‖B.det‖+(T+2*b*a)-T
        ring

end CB5D
