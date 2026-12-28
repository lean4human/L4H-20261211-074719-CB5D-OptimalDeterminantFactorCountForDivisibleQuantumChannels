import Compound
import SingularProduct

open Filter
open scoped Matrix ComplexOrder Topology

namespace CB5D

def IsContraction {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  (1 - Aᴴ * A).PosSemidef

protected theorem IsContraction.one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsContraction (1 : Matrix ι ι ℂ) := by
  simpa [IsContraction] using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)

protected theorem IsContraction.mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (ha : IsContraction A) (hb : IsContraction B) :
    IsContraction (A * B) := by
  have h := hb.add (ha.conjTranspose_mul_mul_same B)
  change (1 - (A * B)ᴴ * (A * B)).PosSemidef
  rw [Matrix.conjTranspose_mul, show 1 - (Bᴴ * Aᴴ) * (A * B) =
    (1 - Bᴴ * B) + Bᴴ * (1 - Aᴴ * A) * B by noncomm_ring]
  exact h

private theorem contraction_closed {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsClosed {A : Matrix ι ι ℂ | IsContraction A} := by
  have hc : Continuous (fun A : Matrix ι ι ℂ => 1 - Aᴴ * A) := by fun_prop
  exact Matrix.posSemidef_is_closed.preimage hc

theorem product_le_one_of_compound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A U : Matrix ι ι ℂ} {a : ι → ℝ}
    (hU : Uᴴ * U = 1) (hgram : Aᴴ * A = U * Matrix.diagonal (fun i => (a i : ℂ) ^ 2) * Uᴴ)
    {k : ℕ} (hc : IsContraction (compound k A)) (s : Set.powersetCard ι k) :
    (∏ i ∈ s.val, a i) ≤ 1 := by
  classical
  let V := compound k U
  let D := Matrix.diagonal (fun t : Set.powersetCard ι k => ∏ i ∈ t.val, (a i : ℂ) ^ 2)
  have hV : Vᴴ * V = 1 := by
    rw [show Vᴴ * V = compound k (Uᴴ * U) by rw [compound_mul, compound_adjoint]]
    rw [hU, compound_one]
  have hdiag : (compound k A)ᴴ * compound k A = V * D * Vᴴ := by
    rw [← compound_adjoint, ← compound_mul, hgram, compound_mul, compound_mul,
      compound_diagonal, compound_adjoint]
  have hp : (1 - V * D * Vᴴ).PosSemidef := by
    change (1 - (compound k A)ᴴ * compound k A).PosSemidef at hc
    rwa [← hdiag]
  have hd := hp.conjTranspose_mul_mul_same V
  have cancel : Vᴴ * (1 - V * D * Vᴴ) * V = 1 - D := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc, hV,
      Matrix.one_mul]
    rw [Matrix.mul_assoc D, hV, Matrix.mul_one]
  rw [cancel] at hd
  have hs : 0 ≤ 1 - ∏ i ∈ s.val, (a i : ℂ) ^ 2 := by
    simpa only [D, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] using
      hd.diag_nonneg (i := s)
  rw [Finset.prod_pow, ← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub] at hs
  have hs' : 0 ≤ 1 - (∏ i ∈ s.val, a i) ^ 2 := by exact_mod_cast hs
  exact le_of_sq_le_sq (by linarith) zero_le_one

private noncomputable def inOrder {d : ℕ} (e : Fin (d * d) ≃ Index d) :=
  Matrix.reindexRingEquiv ℂ e.symm

private theorem inOrder_gram {d : ℕ} (e : Fin (d * d) ≃ Index d)
    {T U : Channel d} {a : Fin (d * d) → ℝ}
    (hgram : Tᴴ * T = U * Matrix.diagonal (fun i => (a (e.symm i) : ℂ) ^ 2) * Uᴴ) :
    (inOrder e T)ᴴ * inOrder e T =
      inOrder e U * Matrix.diagonal (fun i => (a i : ℂ) ^ 2) * (inOrder e U)ᴴ := by
  calc
    _ = inOrder e (Tᴴ * T) := (map_mul (inOrder e) Tᴴ T).symm
    _ = _ := by
      rw [hgram, map_mul, map_mul]
      change inOrder e U * ((Matrix.diagonal (fun i => (a (e.symm i) : ℂ) ^ 2)).submatrix e e) *
        (inOrder e U)ᴴ = _
      simp [Matrix.submatrix_diagonal_equiv, Function.comp_def]

private theorem inOrder_unitary {d : ℕ} (e : Fin (d * d) ≃ Index d) {U : Channel d}
    (hU : Uᴴ * U = 1) : (inOrder e U)ᴴ * inOrder e U = 1 := by
  rw [show (inOrder e U)ᴴ * inOrder e U = inOrder e (Uᴴ * U) from
    (map_mul (inOrder e) Uᴴ U).symm, hU, map_one]

private theorem contraction_limit {d q : ℕ} (e : Fin (d * d) ≃ Index d)
    {T : Channel d} (hT : IsDivisible T)
    (hexp : ∀ E : Channel d, IsGeneratorExponential E →
      IsContraction (compound q (inOrder e E))) :
    IsContraction (compound q (inOrder e T)) := by
  obtain ⟨factors, hfac, hlim⟩ := divisible_approximation hT
  have hcont : Continuous (fun A : Channel d => compound q (inOrder e A)) :=
    (continuous_compound q).comp (continuous_id.matrix_submatrix e e)
  refine contraction_closed.mem_of_tendsto (hcont.continuousAt.tendsto.comp hlim) ?_
  apply Eventually.of_forall
  intro n
  have hprod (l : List (Channel d)) (hl : ∀ E ∈ l, IsGeneratorExponential E) :
      IsContraction (compound q (inOrder e l.prod)) := by
    induction l with
    | nil => simpa only [List.prod_nil, map_one, compound_one] using IsContraction.one
    | cons E rest ih =>
        rw [List.prod_cons, map_mul, compound_mul]
        exact (hexp E (hl E (by simp))).mul (ih fun F hF => hl F (List.mem_cons_of_mem E hF))
  exact hprod (factors n) (hfac n)

theorem admissible_of_compound_exponentials {d k : ℕ} (hk : k < d * d)
    (hexp : ∀ (e : Fin (d * d) ≃ Index d) (E : Channel d), IsGeneratorExponential E →
      IsContraction (compound (d * d - k) (Matrix.reindex e.symm e.symm E))) :
    IsAdmissible d k := by
  refine ⟨hk, fun T hT a ha => det_le_prefix_of_tail hT ha ?_⟩
  obtain ⟨_, _, e, U, hU, hgram⟩ := ha
  let s : Set.powersetCard (Fin (d * d)) (d * d - k) :=
    ⟨Finset.Ici (⟨k, hk⟩ : Fin (d * d)), Fin.card_Ici _⟩
  have hfilter : Finset.univ.filter (fun i : Fin (d * d) => k ≤ i.val) = s.val := by
    ext i
    simp [s, Fin.le_def]
  rw [hfilter]
  exact product_le_one_of_compound (inOrder_unitary e hU) (inOrder_gram e hgram)
    (contraction_limit e hT (hexp e)) s

end CB5D
