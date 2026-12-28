import SharpSpectrum
import Transfer

open NormedSpace Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CB5D
namespace Sharp

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Tail product bounds force every complementary compound to be contractive.
We use the adjoint to turn a row-volume increase into a contradiction. -/
lemma row_contraction {A U : Matrix ι ι ℂ} {a : ι → ℝ}
    (hU : Uᴴ * U = 1) (hgram : Aᴴ * A = U * Matrix.diagonal (fun i => (a i : ℂ)^2) * Uᴴ)
    (ha : ∀ i, 0 ≤ a i) {q : ℕ} (hp : ∀ s : Set.powersetCard ι q, (∏ i ∈ s.val, a i) ≤ 1) :
    (1 - compound q (A * Aᴴ)).PosSemidef := by
  classical
  let V := compound q U
  let D := Matrix.diagonal (fun s : Set.powersetCard ι q => ∏ i ∈ s.val, (a i : ℂ)^2)
  have hv : V * Vᴴ = 1 := by
    rw [show V * Vᴴ = compound q (U * Uᴴ) by rw [compound_mul,compound_adjoint]]
    rw [mul_eq_one_comm.mp hU, compound_one]
  have hd : (1 - D).PosSemidef := by
    unfold D
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro s
    rw [prod_pow, ← Complex.ofReal_prod, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have hn : 0 ≤ ∏ i ∈ s.val, a i := prod_nonneg fun i _ => ha i
    have hs : 0 ≤ 1 - (∏ i ∈ s.val, a i)^2 := by nlinarith [hp s]
    exact_mod_cast hs
  let B := compound q A
  have hb : Bᴴ * B = V * D * Vᴴ := by
    unfold B V D
    rw [← compound_adjoint, ← compound_mul, hgram, compound_mul, compound_mul,
      compound_diagonal, compound_adjoint]
  have hc : (1 - Bᴴ * B).PosSemidef := by
    rw [hb]
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hv] using
      hd.mul_mul_conjTranspose_same V
  rw [compound_mul, compound_adjoint]
  have h := (Matrix.posSemidef_self_mul_conjTranspose (1 - B * Bᴴ)).add
    (hc.mul_mul_conjTranspose_same B)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h
  convert h using 1
  change 1 - B * Bᴴ = _
  noncomm_ring

lemma rows_bound {d k : ℕ} (hk : IsAdmissible d k) {T : Channel d}
    (hd : IsDivisible T) (hn : T.det ≠ 0) :
    ∃ e : Fin (d*d) ≃ Index d,
      (1 - compound (d*d-k) ((T * Tᴴ).submatrix e e)).PosSemidef := by
  obtain ⟨a,ha⟩ := sorted T
  have ht := tail_of_admissible hk hd hn ha
  obtain ⟨hp,hm,e,U,hU,hgram⟩ := ha
  let f := Matrix.reindexRingEquiv ℂ e.symm
  have hu : (f U)ᴴ * f U = 1 := by
    rw [show (f U)ᴴ * f U = f (Uᴴ * U) from (map_mul f Uᴴ U).symm, hU, map_one]
  have hg : (f T)ᴴ * f T = f U * Matrix.diagonal (fun i => (a i : ℂ)^2) * (f U)ᴴ := by
    rw [show (f T)ᴴ * f T = f (Tᴴ * T) from (map_mul f Tᴴ T).symm, hgram, map_mul, map_mul]
    change f U * ((Matrix.diagonal (fun i => (a (e.symm i) : ℂ)^2)).submatrix e e) *
      (f U)ᴴ = _
    simp [Matrix.submatrix_diagonal_equiv, Function.comp_def]
  refine ⟨e, ?_⟩
  change (1 - compound _ (f (T * Tᴴ))).PosSemidef
  rw [map_mul]
  exact row_contraction hu hg hp (fun s => (tail_max hk.1 hp hm s.property).trans ht)

end Sharp
end CB5D
end
