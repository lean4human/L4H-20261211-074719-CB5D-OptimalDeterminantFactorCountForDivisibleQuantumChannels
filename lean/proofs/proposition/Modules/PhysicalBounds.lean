import HighInput
import Baseline
import Compression
import Plane

open scoped Matrix ComplexOrder

namespace CB5D

open MomentAudit (negTwice)

private theorem trace_full_blocks {m : ℕ} (A : SmallMatrix 2) (B : Matrix (Fin 2) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin 2) ℂ) (D : SmallMatrix m) :
    (Matrix.fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private theorem diagonal_model_trace_error {m : ℕ} (C : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ)
    (hC : C.trace=0) (s : ℂ) (hs : C.toBlocks₁₁.trace+(m : ℂ)*s=0) :
    let N := Matrix.fromBlocks C.toBlocks₁₁ 0 0 (s • (1 : SmallMatrix m))
    (N*(C-N)).trace = 0 := by
  intro N
  have hb : C.toBlocks₂₂.trace = (m : ℂ)*s := by
    have h := trace_full_blocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂
    rw [Matrix.fromBlocks_toBlocks, hC] at h
    linear_combination h.symm - hs
  have hmul : (N*C).trace = (C.toBlocks₁₁*C.toBlocks₁₁).trace+s*C.toBlocks₂₂.trace := by
    have h : N * C = N * Matrix.fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ := by
      rw [Matrix.fromBlocks_toBlocks]
    rw [h]
    simp [N, Matrix.fromBlocks_multiply, trace_full_blocks, Matrix.smul_mul, Matrix.trace_smul]
  have hself : (N*N).trace = (C.toBlocks₁₁*C.toBlocks₁₁).trace+s*((m : ℂ)*s) := by
    simp [N, Matrix.fromBlocks_multiply, trace_full_blocks, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, mul_comm]
  rw [Matrix.mul_sub, Matrix.trace_sub, hmul, hself, hb, sub_self]

private theorem conjugate_mul {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℂ} (hV : Vᴴ*V=1) (A B : Matrix κ κ ℂ) :
    (V*A*Vᴴ)*(V*B*Vᴴ) = V*(A*B)*Vᴴ := by
  calc
    _ = V*A*(Vᴴ*V)*B*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V A B]

private theorem determinant_budget (A : SmallMatrix 2) : 2*‖A.det‖ ≤ Residual.hs A := by
  rw [Matrix.det_fin_two, Residual.hs_sum, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  have h := (norm_sub_le (A 0 0*A 1 1) (A 0 1*A 1 0))
  rw [norm_mul, norm_mul] at h
  nlinarith only [h, sq_nonneg (‖A 0 0‖-‖A 1 1‖), sq_nonneg (‖A 0 1‖-‖A 1 0‖)]

private theorem moment_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ha : A.trace=0) :
    (negTwice A*negTwice A).trace.re = Residual.moments (2*(Fintype.card ι : ℝ)) A := by
  rw [MomentAudit.second A ha, show (Aᴴ*A).trace = (Residual.hs A : ℂ) from Residual.pair_diag A,
    Complex.normSq_eq_norm_sq]
  simp [Residual.moments, Residual.energy, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]

theorem all_physical_bounds {d m : ℕ} (hd : 4 ≤ d) (hm : d=2+m) : PhysicalInput d m := by
  intro L hL _ V hV hV' l hl
  let C := Vᴴ*L*V
  let B := C.toBlocks₁₁
  let β := B.trace/2
  let B₀ := B-β • 1
  let s := -(Complex.ofReal (2/(m : ℝ))*β)
  let T := Residual.hs B₀
  let Z := 2*‖B₀.det‖
  let U := Real.sqrt (2*T^2-Z^2)-T
  let X := 2*(1+2/(m : ℝ))^2*Complex.normSq β
  let N := normalComplement m B₀ β
  let L₀ := V*N*Vᴴ
  have hm0 : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hN : N = Matrix.fromBlocks B 0 0 (s • (1 : SmallMatrix m)) :=
    normalComplement_center m B β
  have hβ : 2*β = B.trace := by dsimp only [β]; ring
  have htB : B₀.trace=0 := by
    rw [show B₀ = B-β • 1 by rfl, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    linear_combination -hβ
  have hs : B.trace+(m : ℂ)*s=0 := by
    have hh : (m : ℝ)*(2/(m : ℝ)) = 2 := by field_simp
    have hc : (m : ℂ)*Complex.ofReal (2/(m : ℝ)) = 2 := by exact_mod_cast hh
    change B.trace+(m : ℂ)*(-(Complex.ofReal (2/(m : ℝ))*β))=0
    rw [mul_neg, ← mul_assoc, hc, hβ, add_neg_cancel]
  have hC : C.trace=0 := by
    change (Vᴴ*L*V).trace=0
    rw [Matrix.trace_mul_comm (Vᴴ*L), ← Matrix.mul_assoc, hV', Matrix.one_mul, hL]
  have hLL : L=V*C*Vᴴ := by
    change L=V*(Vᴴ*L*V)*Vᴴ
    rw [← Matrix.mul_assoc V (Vᴴ*L), ← Matrix.mul_assoc V Vᴴ L, hV', Matrix.one_mul,
      Matrix.mul_assoc L V, hV', Matrix.mul_one]
  have hperp : (L₀*(L-L₀)).trace=0 := by
    have hsub : L-L₀=V*(C-N)*Vᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hLL]
    change ((V*N*Vᴴ)*(L-L₀)).trace=0
    rw [hsub, conjugate_mul hV, Residual.frame_trace hV]
    rw [hN]
    exact diagonal_model_trace_error C hC s hs
  have hnt : Residual.hs L₀ = Residual.hs N := by
    exact congrArg Complex.re (Residual.frame_pair hV hV N N)
  have hne : Residual.energy L₀ = Residual.energy N := Residual.frame_energy hV hV N
  have hns : (L₀*L₀).trace=(N*N).trace := by
    change ((V*N*Vᴴ)*(V*N*Vᴴ)).trace=(N*N).trace
    rw [conjugate_mul hV, Residual.frame_trace hV]
  have hvalues : N.trace=0 ∧ ((m : ℝ)+2)*Residual.hs N = ((m : ℝ)+2)*T+m*X ∧
      ‖(N*N).trace‖ ≤ Z+Residual.hs N-T := baseline_mass_tau m hm0 B₀ htB β
  obtain ⟨htrace, hmass, htau⟩ := hvalues
  have hT : 0 ≤ T := Residual.hs_pos B₀
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hZT : Z ≤ T := determinant_budget B₀
  have hZsq := pow_le_pow_left₀ hZ hZT 2
  have hrad : 0 ≤ 2*T^2-Z^2 := by nlinarith only [hZsq, sq_nonneg T]
  have hU : 0 ≤ U := sub_nonneg.mpr (by
    calc
      T = Real.sqrt (T^2) := (Real.sqrt_sq hT).symm
      _ ≤ Real.sqrt (2*T^2-Z^2) := Real.sqrt_le_sqrt (by linarith only [hZsq]))
  have hUeq : U^2+2*T*U=T^2-Z^2 := by
    unfold U
    nlinarith only [Real.sq_sqrt hrad]
  have hcap : Z+U ≤ T := by
    have hroot : Real.sqrt (2*T^2-Z^2) ≤ 2*T-Z :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hZT,hT], by nlinarith only [sq_nonneg (T-Z)]⟩
    unfold U
    linarith only [hroot]
  have hX : 0 ≤ X := by
    unfold X
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg β)
  have hmom : Residual.moments (2*(d : ℝ)) L₀ ≤ 8*T^2+2*m*(T+X)^2-m*(X-Z)^2 := by
    unfold Residual.moments
    rw [hne, hnt, hns]
    change Residual.moments (2*(d : ℝ)) N ≤ _
    have hcard : d = Fintype.card (Fin 2 ⊕ Fin m) := by simp [hm]
    rw [hcard, ← moment_identity N htrace]
    exact baseline_second_moment m hm0 B₀ htB β
  have hcomp : 2*T+U ≤ l := by
    have hCbound := negTwice_scalar_bound_change L V hV hV' l hl
    have hBbound := compression_scalar_bound (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin m) C l hCbound
    change ((l : ℂ) • (1 : Channel 2) - negTwice B).PosSemidef at hBbound
    have hshift : negTwice B₀ = negTwice B := negTwice_scalar_shift B β
    rw [← hshift] at hBbound
    have h : T+Real.sqrt (2*T^2-Z^2) ≤ l := traceless_plane_scalar_bound B₀ htB hBbound
    unfold U
    linarith only [h]
  refine ⟨s,T,Z,U,X,?_,?_,?_,hT,hX,hU,hcap,hUeq,?_,?_,hcomp⟩
  · exact hs
  · simpa only [L₀, hN] using hperp
  · simpa only [L₀, hN] using (show ((m : ℝ)+2)*Residual.hs L₀ = _ by rw [hnt, hmass])
  · have h : ‖(L₀*L₀).trace‖ ≤ Z+Residual.hs L₀-T := by
      rw [hns, hnt]
      exact htau
    simpa only [L₀, hN] using h
  · have heq : 8*T^2-(2*T+U)^2=2*T^2+2*Z^2+U^2 := by nlinarith only [hUeq]
    have h := sub_le_sub_right hmom ((2*T+U)^2)
    simpa only [L₀, hN] using (show Residual.moments (2*(d : ℝ)) L₀-(2*T+U)^2 ≤ _ by
      linarith only [h, heq])

end CB5D
