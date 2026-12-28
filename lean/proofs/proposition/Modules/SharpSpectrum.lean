import SingularProduct

open NormedSpace Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CB5D
namespace Sharp

/-- The sorted spectrum witness required by the frozen proposition exists. -/
theorem sorted {d : ℕ} (T : Channel d) : ∃ s, IsSortedSpectrum T s := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self T
  let H := hp.isHermitian
  let b : Fin (d*d) ≃ Index d := (Fintype.equivFinOfCardEq (by simp [Index])).symm
  let f := fun i => Real.sqrt (H.eigenvalues (b i))
  let e := (Tuple.sort f).trans b
  refine ⟨f ∘ Tuple.sort f, fun _ => Real.sqrt_nonneg _, Tuple.monotone_sort f, e,
    H.eigenvectorUnitary, Matrix.UnitaryGroup.star_mul_self _, ?_⟩
  have he : (fun i => (((f ∘ Tuple.sort f) (e.symm i)) : ℂ)^2) =
      (RCLike.ofReal ∘ H.eigenvalues : Index d → ℂ) := by
    funext i
    change ((Real.sqrt (H.eigenvalues (e (e.symm i)))) : ℂ)^2 = ↑(H.eigenvalues i)
    rw [e.apply_symm_apply, ← Complex.ofReal_pow, Real.sq_sqrt (hp.eigenvalues_nonneg i)]
  rw [he]
  exact H.spectral_theorem

/-- Exchange the indices below the cutoff for the missing ones above it. -/
lemma tail_max {n k : ℕ} (hk : k < n) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hm : Monotone a) {s : Finset (Fin n)} (hs : s.card = n-k) :
    (∏ i ∈ s, a i) ≤ ∏ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), a i := by
  let t := univ.filter (fun i : Fin n => k ≤ i.val)
  have ht : t.card = n-k := by
    have he : t = Ici (⟨k,hk⟩ : Fin n) := by ext; simp [t,Fin.le_def]
    rw [he, Fin.card_Ici]
  have hc : (s \ t).card = (t \ s).card := by
    have h := card_sdiff_add_card_inter s t
    have j := card_sdiff_add_card_inter t s
    rw [inter_comm] at j
    omega
  let e := Finset.equivOfCardEq hc
  change _ ≤ ∏ i ∈ t, a i
  rw [← prod_inter_mul_prod_sdiff s t, ← prod_inter_mul_prod_sdiff t s, inter_comm t s]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => ha i)
  rw [← prod_finset_coe a (s \ t), ← prod_finset_coe a (t \ s)]
  refine le_trans (b := ∏ i : ↥(s \ t), a (e i).val) ?_ (le_of_eq (e.prod_comp (fun i => a i.val)))
  apply prod_le_prod₀ (fun i _ => ha _)
  intro i _
  apply hm
  have hi := (mem_sdiff.mp i.property).2
  have hj := (mem_sdiff.mp (e i).property).1
  simp only [t, mem_filter, mem_univ, true_and, not_le] at hi hj
  exact Fin.le_def.mpr (le_trans hi.le hj)

lemma tail_of_admissible {d k : ℕ} (hk : IsAdmissible d k) {T : Channel d}
    (hd : IsDivisible T) (hn : T.det ≠ 0) {a : Fin (d*d) → ℝ} (ha : IsSortedSpectrum T a) :
    (∏ i ∈ univ.filter (fun i : Fin (d*d) => k ≤ i.val), a i) ≤ 1 := by
  obtain ⟨r,hr,hp,hu⟩ := hk.2 T hd a ha
  have hpos : 0 < r := hp.lt_of_ne (fun h => hn (by rw [hr, ← h, Complex.ofReal_zero]))
  have hleft := hpos.trans_le hu
  rw [det_sortedSpectrum ha hr hp, ← prod_filter_mul_prod_filter_not _
    (fun i : Fin (d*d) => i.val < k) a] at hu
  simp only [not_lt] at hu
  exact le_of_mul_le_mul_left (hu.trans_eq (mul_one _).symm) hleft

end Sharp
end CB5D
end
