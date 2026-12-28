import SharpReverse
import SharpRows

open NormedSpace Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CB5D
namespace Sharp

variable {d k : ℕ}

/-- Choose q stable rows including the destination population. -/
lemma choose_rows (a b : Fin d) (hab : a ≠ b) (e : Fin (d*d) ≃ Index d)
    {q : ℕ} (hq : 0 < q) (hu : q ≤ (d-1)*(d-1)) :
    ∃ s : Set.powersetCard (Fin (d*d)) q, e.symm (a,a) ∈ s.val ∧
      ∀ i ∈ s.val, stable b (e i) := by
  let t := univ.erase b
  let u := (t ×ˢ t).map e.symm.toEmbedding
  have hc : u.card = (d-1)*(d-1) := by simp [u,t,card_erase_of_mem]
  have hsub : {e.symm (a,a)} ⊆ u := by
    simp [singleton_subset_iff,u,t,hab]
  obtain ⟨s,hs,hsu,hcard⟩ := exists_subsuperset_card_eq (n:=q) hsub
    (by rw [card_singleton]; exact hq) (by rwa [hc])
  refine ⟨⟨s,hcard⟩, hs (mem_singleton_self _), fun i hi => ?_⟩
  have hm := hsu hi
  simpa [u,t,mem_map_equiv,stable] using hm

/-- The Gram determinant on these rows is exactly 1 + (1-exp(-1))². -/
theorem strict_minor (a b : Fin d) (hab : a ≠ b) (e : Fin (d*d) ≃ Index d)
    {q : ℕ} (hq : 0 < q) (hu : q ≤ (d-1)*(d-1)) :
    ¬ (1 - compound q (((exp (jump a b)) * (exp (jump a b))ᴴ).submatrix e e)).PosSemidef := by
  classical
  intro h
  obtain ⟨s,ha,hs⟩ := choose_rows a b hab e hq hu
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  have hf (i : Fin q) : stable b (e (f i)) :=
    hs _ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i,rfl⟩)
  obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mpr ha
  have hje : e (f j) = (a,a) := by
    rw [show f j = e.symm (a,a) from hj, e.apply_symm_apply]
  have hin : Function.Injective (fun i => e (f i)) := e.injective.comp f.injective
  let G := (exp (jump a b)) * (exp (jump a b))ᴴ
  have eq : (G.submatrix e e).submatrix f f =
      Matrix.diagonal (fun i => if i = j then (↑(1+gain^2:ℝ) : ℂ) else 1) := by
    ext i l
    dsimp only [G]
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,
      gram a b hab _ _ (hf i) (hf l), Matrix.diagonal_apply]
    have hi : e (f i) = (a,a) ↔ i = j := by rw [← hje]; exact hin.eq_iff
    have hl : e (f i) = e (f l) ↔ i = l := hin.eq_iff
    simp only [hi,hl]
  have val : compound q (G.submatrix e e) s s = (↑(1+gain^2:ℝ) : ℂ) := by
    rw [compound_apply,eq,Matrix.det_diagonal]
    simp
  have hn := h.diag_nonneg (i:=s)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,val,← Complex.ofReal_one,← Complex.ofReal_sub] at hn
  have hr : 0 ≤ (1:ℝ) - (1+gain^2) := by exact_mod_cast hn
  nlinarith [gain_pos]

end Sharp

/-- Sharpness in the frozen predicate. The example is due to Caro and Graswald,
arXiv:2009.06666v3, Examples 4.12 and 4.17. -/
theorem not_admissible_of_gt {d k : ℕ} (hd : 2 ≤ d) (hl : 2*d-2 < k) (hu : k < d*d) :
    ¬ IsAdmissible d k := by
  intro hk
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  obtain ⟨e,h⟩ := Sharp.rows_bound hk (Sharp.divisible a b) (Sharp.determinant_ne a b)
  have hi : d*d-k ≤ (d-1)*(d-1) := by
    have he : (d-1)*(d-1) + 2*d = d*d+1 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
      rw [hm,show 2+m-1 = m+1 by omega]
      ring
    omega
  exact Sharp.strict_minor a b hab e (by omega) hi h

/-- The maximum part once admissibility at the proposed cutoff is available. -/
theorem greatest_of_endpoint {d : ℕ} (hd : 2 ≤ d) (he : IsAdmissible d (2*d-2)) :
    IsGreatest {k | IsAdmissible d k} (2*d-2) := by
  refine ⟨he, ?_⟩
  intro k hk
  change IsAdmissible d k at hk
  exact le_of_not_gt fun h => not_admissible_of_gt hd h hk.1 hk

end CB5D
end
