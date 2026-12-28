import Mathlib

open scoped ComplexInnerProductSpace

namespace CB5D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_two_plane (hd : 2 ≤ Module.finrank ℂ E) (v w : E) (hv : v ≠ 0) :
    ∃ P : Submodule ℂ E, Module.finrank ℂ P = 2 ∧ v ∈ P ∧ w ∈ P := by
  let V := Submodule.span ℂ ({v} : Set E)
  have hV : Module.finrank ℂ V = 1 := finrank_span_singleton hv
  have hvV : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
  by_cases hw : w ∈ V
  · have hd' : Module.finrank ℂ V < Module.finrank ℂ E := by omega
    obtain ⟨x, hx⟩ := V.exists_of_finrank_lt hd'
    have hxV : x ∉ V := by simpa only [one_smul] using hx 1 one_ne_zero
    exact ⟨V ⊔ Submodule.span ℂ ({x} : Set E), by rw [Submodule.finrank_sup_span_singleton hxV, hV],
      Submodule.mem_sup_left hvV, Submodule.mem_sup_left hw⟩
  · exact ⟨V ⊔ Submodule.span ℂ ({w} : Set E), by rw [Submodule.finrank_sup_span_singleton hw, hV],
      Submodule.mem_sup_left hvV, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w))⟩

omit [FiniteDimensional ℂ E] in
theorem exists_two_plane_basis (hd : Module.finrank ℂ E = 2) (v : E) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℂ E, b 0 = v := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  have : Fact (Module.finrank ℂ E = 1 + 1) := ⟨hd⟩
  let K := (Submodule.span ℂ ({v} : Set E))ᗮ
  let b₁ : OrthonormalBasis (Fin 1) ℂ K := OrthonormalBasis.fromOrthogonalSpanSingleton 1 hvne
  let w : E := (b₁ 0 : K)
  have hnorm : ‖w‖ = 1 := b₁.norm_eq_one 0
  have horth : ⟪v, w⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton v)) (b₁ 0).prop
  have horth' : ⟪w, v⟫ = 0 := inner_eq_zero_symm.mp horth
  let f : Fin 2 → E := ![v, w]
  have h : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, horth, horth', inner_self_eq_norm_sq_to_K, hv, hnorm]
  have hspan := h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hd])
  refine ⟨OrthonormalBasis.mk h hspan.ge, ?_⟩
  simpa only [OrthonormalBasis.coe_mk] using (show f 0 = v from rfl)

omit [FiniteDimensional ℂ E] in
theorem exists_joined_basis {m : ℕ} (P : Submodule ℂ E)
    (b : OrthonormalBasis (Fin 2) ℂ P) (c : OrthonormalBasis (Fin m) ℂ Pᗮ)
    (hd : Module.finrank ℂ E = 2 + m) :
    ∃ a : OrthonormalBasis (Fin 2 ⊕ Fin m) ℂ E,
      (∀ i, a (Sum.inl i) = (b i : E)) ∧ ∀ j, a (Sum.inr j) = (c j : E) := by
  let f : Fin 2 ⊕ Fin m → E := Sum.elim (fun i => (b i : E)) (fun j => (c j : E))
  have h : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simpa only [f, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using (orthonormal_iff_ite.mp b.orthonormal i j)
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      exact Submodule.inner_right_of_mem_orthogonal (b i).prop (c j).prop
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      exact inner_eq_zero_symm.mp (Submodule.inner_right_of_mem_orthogonal (b j).prop (c i).prop)
    · simpa only [f, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using (orthonormal_iff_ite.mp c.orthonormal i j)
  have hspan := h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Fintype.card_sum, hd])
  refine ⟨OrthonormalBasis.mk h hspan.ge, ?_, ?_⟩
  · intro i
    simpa only [OrthonormalBasis.coe_mk] using (show f (Sum.inl i) = (b i : E) from rfl)
  · intro j
    simpa only [OrthonormalBasis.coe_mk] using (show f (Sum.inr j) = (c j : E) from rfl)

theorem exists_singular_plane_bases {m : ℕ} (hd : Module.finrank ℂ E = 2+m)
    (v u : E) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ∃ a b : OrthonormalBasis (Fin 2 ⊕ Fin m) ℂ E,
      a (Sum.inl 0) = v ∧ b (Sum.inl 0) = u ∧ ∀ j, a (Sum.inr j) = b (Sum.inr j) := by
  have hvne : v ≠ 0 := by intro h; simp [h] at hv
  obtain ⟨P, hp, hvP, huP⟩ := exists_two_plane (by omega) v u hvne
  obtain ⟨a, ha⟩ := exists_two_plane_basis hp (⟨v, hvP⟩ : P) hv
  obtain ⟨b, hb⟩ := exists_two_plane_basis hp (⟨u, huP⟩ : P) hu
  have hperp : Module.finrank ℂ Pᗮ = m := by
    have h := P.finrank_add_finrank_orthogonal
    omega
  let c := (stdOrthonormalBasis ℂ Pᗮ).reindex (finCongr hperp)
  obtain ⟨a', ha0, hac⟩ := exists_joined_basis P a c hd
  obtain ⟨b', hb0, hbc⟩ := exists_joined_basis P b c hd
  refine ⟨a', b', ?_, ?_, fun j => (hac j).trans (hbc j).symm⟩
  · rw [ha0, ha]
  · rw [hb0, hb]

end CB5D
