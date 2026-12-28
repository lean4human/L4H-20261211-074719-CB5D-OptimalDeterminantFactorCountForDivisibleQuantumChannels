import Generator

open scoped Matrix ComplexOrder

namespace CB5D

open MomentAudit (lr lr_entry negTwice)

def flatten {d : ℕ} (X : SmallMatrix d) : Index d → ℂ := fun u => X u.1 u.2

def jumpAction {d : ℕ} (L X : SmallMatrix d) : SmallMatrix d :=
  (Lᴴ * L) * X + X * (Lᴴ * L) - L * X * Lᴴ - Lᴴ * X * L

private theorem lr_mulVec {d : ℕ} (A B X : SmallMatrix d) :
    lr A B *ᵥ flatten X = flatten (A * X * B) := by
  funext u
  rcases u with ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lr_entry, flatten,
    Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem jumpAction_mulVec {d : ℕ} (L X : SmallMatrix d) :
    negTwice L *ᵥ flatten X = flatten (jumpAction L X) := by
  simp only [negTwice, Matrix.sub_mulVec, Matrix.add_mulVec, lr_mulVec, Matrix.one_mul,
    Matrix.mul_one, jumpAction]
  rfl

theorem eigenvalue_le_scalar_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {v : ι → ℂ} (hv : v ≠ 0) {x z : ℝ}
    (hA : ((x : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (he : A *ᵥ v = (z : ℂ) • v) : z ≤ x := by
  classical
  have h := hA.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, ← sub_smul, dotProduct_smul] at h
  have hnorm : 0 < (star v ⬝ᵥ v).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    have hval (i : ι) : ((starRingEnd ℂ) (v i) * v i).re = Complex.normSq (v i) := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp only [hval]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _,
      Complex.normSq_pos.mpr hi⟩
  have hreal := (Complex.nonneg_iff.mp h).1
  rw [smul_eq_mul, ← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hreal
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hreal hnorm)

private theorem traceless_two_square (L : SmallMatrix 2) (hz : L.trace = 0) :
    L * L = (-L.det) • 1 := by
  rw [Matrix.trace_fin_two] at hz
  have h11 : L 1 1 = -L 0 0 := by apply eq_neg_iff_add_eq_zero.mpr; rwa [add_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.smul_apply, h11] <;> ring

private theorem traceless_two_anticommutator (L : SmallMatrix 2) (hz : L.trace = 0) :
    Lᴴ * L + L * Lᴴ = (Lᴴ * L).trace • 1 := by
  rw [Matrix.trace_fin_two] at hz
  have h11 : L 1 1 = -L 0 0 := by apply eq_neg_iff_add_eq_zero.mpr; rwa [add_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.conjTranspose_apply,
      Matrix.smul_apply, h11] <;> ring

private theorem plane_scalar_bound_of_pos (L : SmallMatrix 2) (hz : L.trace = 0) {T δ x : ℝ}
    (hT : (Lᴴ * L).trace = (T : ℂ)) (hδ : 0 < δ)
    (hD : (Lᴴ * L - L * Lᴴ) * (Lᴴ * L - L * Lᴴ) = (δ : ℂ) • 1)
    (hx : ((x : ℂ) • (1 : Channel 2) - negTwice L).PosSemidef) :
    T + Real.sqrt (T^2 + δ) ≤ x := by
  let Q := Lᴴ * L
  let P := L * Lᴴ
  let D := Q - P
  have hQ : Q + P = (T : ℂ) • 1 := (traceless_two_anticommutator L hz).trans (by rw [hT])
  have hcancel : L * P * Lᴴ = Lᴴ * Q * L := by
    have hs := traceless_two_square L hz
    have ha : Lᴴ * Lᴴ = (star (-L.det)) • 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        using congrArg Matrix.conjTranspose hs
    calc
      L * P * Lᴴ = (L * L) * (Lᴴ * Lᴴ) := by unfold P; noncomm_ring
      _ = (Lᴴ * Lᴴ) * (L * L) := by simp [hs, ha, smul_smul, mul_comm]
      _ = Lᴴ * Q * L := by unfold Q; noncomm_ring
  have hactI : jumpAction L 1 = D := by simp [jumpAction, Q, P, D]; abel
  have hactD : jumpAction L D = (δ : ℂ) • 1 + (2 * T : ℂ) • D := by
    calc
      jumpAction L D = Q * D + D * Q - P * P + Q * Q := by
        have hleft : L * D * Lᴴ = P * P - L * P * Lᴴ := by unfold D Q P; noncomm_ring
        have hright : Lᴴ * D * L = Lᴴ * Q * L - Q * Q := by unfold D Q P; noncomm_ring
        unfold jumpAction
        rw [hleft, hright, hcancel]
        abel
      _ = D * D + (Q + P) * D + D * (Q + P) := by unfold D; noncomm_ring
      _ = _ := by rw [show D * D = (δ : ℂ) • 1 from hD, hQ, Matrix.smul_mul, Matrix.mul_smul,
                    Matrix.one_mul, Matrix.mul_one, add_assoc, ← add_smul, ← two_mul]
  let z := T + Real.sqrt (T^2 + δ)
  have hz2 : z ^ 2 = 2 * T * z + δ := by
    have h := Real.sq_sqrt (show 0 ≤ T^2 + δ by positivity)
    unfold z
    nlinarith only [h]
  let W : SmallMatrix 2 := (δ : ℂ) • 1 + (z : ℂ) • D
  have hW : jumpAction L W = (z : ℂ) • W := by
    have hlin : jumpAction L W = (δ : ℂ) • jumpAction L 1 + (z : ℂ) • jumpAction L D := by
      simp only [W, jumpAction, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_sub]
      abel
    rw [hlin, hactI, hactD]
    have hzC : (z : ℂ) * (z : ℂ) = 2 * (T : ℂ) * (z : ℂ) + δ := by exact_mod_cast (by simpa [pow_two] using hz2)
    simp only [W, smul_add, smul_smul, hzC, add_smul]
    rw [mul_comm (z : ℂ) (2 * (T : ℂ))]
    abel
  have htrace : W.trace = 2 * (δ : ℂ) := by
    simp [W, D, Q, P, Matrix.trace_smul, Matrix.trace_mul_comm L Lᴴ, mul_comm]
  have hv : flatten W ≠ 0 := by
    intro h
    have hzero : W = 0 := Matrix.ext fun i j => congrFun h (i, j)
    rw [hzero, Matrix.trace_zero] at htrace
    have hd0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    exact (mul_ne_zero (by norm_num) hd0) htrace.symm
  apply eigenvalue_le_scalar_bound hv hx
  rw [jumpAction_mulVec, hW]
  rfl

private theorem two_anticommute (B X : SmallMatrix 2) (hB : B.trace = 0) (hX : X.trace = 0)
    (hBX : (B * X).trace = 0) : B * X = -(X * B) := by
  have hh : B * X + X * B = (B * X).trace • 1 := by
    rw [Matrix.trace_fin_two] at hB hX
    have hb : B 1 1 = -B 0 0 := by apply eq_neg_iff_add_eq_zero.mpr; rwa [add_comm]
    have hx : X 1 1 = -X 0 0 := by apply eq_neg_iff_add_eq_zero.mpr; rwa [add_comm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two, hb, hx] <;> ring
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [hBX] using hh)

private def tracelessCoordinates : (Fin 3 → ℂ) →ₗ[ℂ] SmallMatrix 2 where
  toFun a := !![a 0, a 1; a 2, -a 0]
  map_add' := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    abel
  map_smul' := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem exists_anticommuting (L : SmallMatrix 2) (hL : L.trace = 0) :
    ∃ X : SmallMatrix 2, X ≠ 0 ∧ L * X = -(X * L) ∧ Lᴴ * X = -(X * Lᴴ) := by
  let F : (Fin 3 → ℂ) →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun a => ((L * tracelessCoordinates a).trace, (Lᴴ * tracelessCoordinates a).trace)
      map_add' := by intro a b; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro a b; simp [Matrix.trace_smul] }
  have hdim : Module.finrank ℂ (ℂ × ℂ) < Module.finrank ℂ (Fin 3 → ℂ) := by
    simp [Module.finrank_prod]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hdim)
  let X := tracelessCoordinates v
  have hX : X.trace = 0 := by simp [X, tracelessCoordinates, Matrix.trace_fin_two]
  have hcoeff : (L * X).trace = 0 ∧ (Lᴴ * X).trace = 0 := by
    have h := LinearMap.mem_ker.mp hv
    change ((L * X).trace, (Lᴴ * X).trace) = 0 at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hn : X ≠ 0 := by
    intro h
    apply hv0
    funext i
    fin_cases i
    · simpa [X, tracelessCoordinates] using congrArg (fun A : SmallMatrix 2 => A 0 0) h
    · simpa [X, tracelessCoordinates] using congrArg (fun A : SmallMatrix 2 => A 0 1) h
    · simpa [X, tracelessCoordinates] using congrArg (fun A : SmallMatrix 2 => A 1 0) h
  exact ⟨X, hn, two_anticommute L X hL hX hcoeff.1,
    two_anticommute Lᴴ X (by rw [Matrix.trace_conjTranspose, hL, star_zero]) hX hcoeff.2⟩

theorem plane_scalar_bound (L : SmallMatrix 2) (hz : L.trace = 0) {T δ x : ℝ}
    (hT : (Lᴴ * L).trace = (T : ℂ)) (hδ : 0 ≤ δ)
    (hD : (Lᴴ * L - L * Lᴴ) * (Lᴴ * L - L * Lᴴ) = (δ : ℂ) • 1)
    (hx : ((x : ℂ) • (1 : Channel 2) - negTwice L).PosSemidef) :
    T + Real.sqrt (T^2 + δ) ≤ x := by
  rcases hδ.eq_or_lt with hδ | hδ
  · subst δ
    let Q := Lᴴ * L
    let P := L * Lᴴ
    have hD' : (Q - P)ᴴ = Q - P := by
      simp [Q, P, Matrix.conjTranspose_mul]
    have heq : Q = P := by
      apply sub_eq_zero.mp
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [hD', show (Q - P) * (Q - P) = (↑(0 : ℝ) : ℂ) • 1 from hD]
      simp
    have hQ : Q = ((T : ℂ) / 2) • 1 := by
      have hsum : Q + Q = (T : ℂ) • 1 := by
        have hs : Q + P = (T : ℂ) • 1 := (traceless_two_anticommutator L hz).trans (by rw [hT])
        simpa only [← heq] using hs
      calc
        Q = (1 / 2 : ℂ) • ((2 : ℂ) • Q) := by rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
        _ = _ := by
          rw [two_smul, hsum, smul_smul]
          congr 1
          ring
    obtain ⟨X, hX, hl, hr⟩ := exists_anticommuting L hz
    have hf : jumpAction L X = (2 * (T : ℂ)) • X := by
      have c₁ : L * X * Lᴴ = -(X * P) := by rw [hl, Matrix.neg_mul, Matrix.mul_assoc]
      have c₂ : Lᴴ * X * L = -(X * Q) := by rw [hr, Matrix.neg_mul, Matrix.mul_assoc]
      change Q * X + X * Q - L * X * Lᴴ - Lᴴ * X * L = _
      rw [c₁, c₂, ← heq, hQ]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      module
    have hxv : flatten X ≠ 0 := fun h => hX (Matrix.ext fun i j => congrFun h (i, j))
    have hle : 2 * T ≤ x := by
      apply eigenvalue_le_scalar_bound hxv hx
      rw [jumpAction_mulVec, hf, Complex.ofReal_mul]
      rfl
    have hn : 0 ≤ T := by
      have h := (Matrix.posSemidef_conjTranspose_mul_self L).trace_nonneg
      rw [hT] at h
      exact_mod_cast h
    simpa only [add_zero, Real.sqrt_sq hn, ← two_mul] using hle
  · exact plane_scalar_bound_of_pos L hz hT hδ hD hx

theorem traceless_plane_scalar_bound (L : SmallMatrix 2) (hz : L.trace = 0) {x : ℝ}
    (hx : ((x : ℂ) • (1 : Channel 2) - negTwice L).PosSemidef) :
    let T := (Lᴴ*L).trace.re
    let Z := 2*‖L.det‖
    T + Real.sqrt (2*T^2-Z^2) ≤ x := by
  intro T Z
  let Q := Lᴴ*L
  let P := L*Lᴴ
  let D := Q-P
  have ht : Q.trace = (T : ℂ) :=
    ((RCLike.conj_eq_iff_re (K := ℂ)).mp ((Matrix.trace_conjTranspose Q).symm.trans
      (congrArg Matrix.trace (Matrix.isHermitian_conjTranspose_mul_self L).eq))).symm
  have hsum : Q+P = (T : ℂ) • 1 := (traceless_two_anticommutator L hz).trans (by rw [ht])
  have hs := traceless_two_square L hz
  have ha : Lᴴ*Lᴴ = star (-L.det) • 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose hs
  have hqp : Q*P = (Complex.normSq L.det : ℂ) • 1 := by
    calc
      _ = Lᴴ*(L*L)*Lᴴ := by dsimp only [Q, P]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha, smul_smul]
        congr 1
        rw [← Complex.mul_conj, ← Complex.star_def, star_neg]
        ring
  have hpq : P*Q = (Complex.normSq L.det : ℂ) • 1 := by
    calc
      P*Q = ((Q+P)-Q)*Q := by simp
      _ = Q*((Q+P)-Q) := by
        rw [hsum, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simpa only [add_sub_cancel_left] using hqp
  have hD : D*D = ((T^2-Z^2 : ℝ) : ℂ) • 1 := by
    calc
      _ = (Q+P)*(Q+P) - Q*P - P*Q - Q*P - P*Q := by unfold D; noncomm_ring
      _ = _ := by
        rw [hsum, hqp, hpq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        simp only [← sub_smul]
        congr 1
        push_cast
        dsimp only [Z]
        rw [← Complex.sq_norm]
        push_cast
        ring
  have hδ : 0 ≤ T^2-Z^2 := by
    have hh : Dᴴ = D := by simp [D, Q, P, Matrix.conjTranspose_mul]
    have hp := (Matrix.posSemidef_conjTranspose_mul_self D).diag_nonneg (i := 0)
    rw [hh, hD] at hp
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hp
    exact_mod_cast hp
  have h := plane_scalar_bound L hz ht hδ hD hx
  rwa [show T^2+(T^2-Z^2) = 2*T^2-Z^2 by ring] at h

end CB5D
