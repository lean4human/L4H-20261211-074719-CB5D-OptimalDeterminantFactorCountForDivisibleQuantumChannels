import Generator

open scoped Matrix ComplexOrder Kronecker

namespace CB5D

open MomentAudit (lr lr_entry negTwice)

section IndexCompression

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def residualRows (e : κ ↪ ι) (L : Matrix ι ι ℂ) : Matrix ι κ ℂ :=
  fun i j => if i ∈ Set.range e then 0 else L i (e j)

omit [DecidableEq κ] in
private theorem gram_compression (e : κ ↪ ι) (L : Matrix ι ι ℂ) :
    (Lᴴ * L).submatrix e e = (L.submatrix e e)ᴴ * L.submatrix e e +
      (residualRows e L)ᴴ * residualRows e L := by
  classical
  ext i j
  let S : Finset ι := Finset.univ.map e
  let f := fun t => star (L t (e i)) * L t (e j)
  have hS (t : ι) : t ∈ S ↔ t ∈ Set.range e := by simp [S, Set.mem_range]
  have h1 : ((L.submatrix e e)ᴴ * L.submatrix e e) i j = ∑ t ∈ S, f t := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, S, Finset.sum_map, f]
  have h2 : ((residualRows e L)ᴴ * residualRows e L) i j = ∑ t ∈ Sᶜ, f t := by
    have hfilter : Sᶜ = Finset.univ.filter (fun t => t ∉ S) := by ext t; simp
    rw [Matrix.mul_apply, hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∈ S
    · have hr := (hS t).mp ht
      simp [residualRows, hr, ht]
    · have hr : t ∉ Set.range e := fun h => ht ((hS t).mpr h)
      simp [residualRows, hr, ht, f]
  rw [Matrix.add_apply, h1, h2, Finset.sum_add_sum_compl]
  rfl

theorem compression_remainder (e : κ ↪ ι) (L : Matrix ι ι ℂ) :
    let p := fun u : κ × κ => (e u.1, e u.2)
    ((negTwice L).submatrix p p - negTwice (L.submatrix e e)).PosSemidef := by
  classical
  let R := residualRows e L
  let Q := Rᴴ * R
  let B := L.submatrix e e
  let p := fun u : κ × κ => (e u.1, e u.2)
  have hQ : Q.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hg (i j : κ) := congrArg (fun A : Matrix κ κ ℂ => A i j) (gram_compression e L)
  have hId (i j : κ) : (1 : Matrix ι ι ℂ) (e i) (e j) = (1 : Matrix κ κ ℂ) i j := by
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hd : (negTwice L).submatrix p p - negTwice B = lr Q 1 + lr 1 Q := by
    ext ⟨i, j⟩ ⟨a, b⟩
    simp only [Matrix.submatrix_apply] at hg
    simp only [negTwice, Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, p, lr_entry,
      hId, hg, Matrix.conjTranspose_apply, B]
    ring
  change ((negTwice L).submatrix p p - negTwice B).PosSemidef
  rw [hd]
  have h1 : (1 : Matrix κ κ ℂ).PosSemidef := Matrix.PosSemidef.one
  have hleft : (lr Q (1 : Matrix κ κ ℂ)).PosSemidef := by
    simpa only [lr, Matrix.transpose_one] using hQ.kronecker h1
  have hright : (lr (1 : Matrix κ κ ℂ) Q).PosSemidef := h1.kronecker hQ.transpose
  exact hleft.add hright

theorem compression_scalar_bound (e : κ ↪ ι) (L : Matrix ι ι ℂ) (x : ℝ)
    (hx : ((x : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) - negTwice L).PosSemidef) :
    ((x : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) - negTwice (L.submatrix e e)).PosSemidef := by
  let p := fun u : κ × κ => (e u.1, e u.2)
  have hp : Function.Injective p := fun a b h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  have h := (hx.submatrix p).add (compression_remainder e L)
  have heq : ((x : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) - negTwice L).submatrix p p +
      ((negTwice L).submatrix p p - negTwice (L.submatrix e e)) =
      (x : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) - negTwice (L.submatrix e e) := by
    have h1 : ((x : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ)).submatrix p p =
        (x : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) := by
      change (x : ℂ) • ((1 : Matrix (ι × ι) (ι × ι) ℂ).submatrix p p) = _
      rw [Matrix.submatrix_one _ hp]
    rw [Matrix.submatrix_sub]
    change (((x : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ)).submatrix p p - (negTwice L).submatrix p p) +
      ((negTwice L).submatrix p p - negTwice (L.submatrix e e)) = _
    rw [h1]
    abel
  rwa [heq] at h

end IndexCompression

private def tensorChange {ι κ : Type} (U : Matrix ι κ ℂ) :
    Matrix (ι × ι) (κ × κ) ℂ := U ⊗ₖ Uᴴᵀ

private theorem tensorChange_iso {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) : (tensorChange U)ᴴ * tensorChange U = 1 := by
  rw [tensorChange, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hU,
    Matrix.transpose_one, Matrix.one_kronecker_one]

private theorem lr_change {ι κ : Type} [Fintype ι] [Fintype κ]
    (U : Matrix ι κ ℂ) (L R : Matrix ι ι ℂ) :
    (tensorChange U)ᴴ * lr L R * tensorChange U = lr (Uᴴ*L*U) (Uᴴ*R*U) := by
  simp only [tensorChange, lr, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem negTwice_change {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (hu : Uᴴ*U = 1) (hv : U*Uᴴ = 1) :
    (tensorChange U)ᴴ * negTwice L * tensorChange U = negTwice (Uᴴ*L*U) := by
  have hh : (Uᴴ*L*U)ᴴ = Uᴴ*Lᴴ*U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hQ : (Uᴴ*L*U)ᴴ*(Uᴴ*L*U) = Uᴴ*(Lᴴ*L)*U := by
    rw [hh]
    calc
      _ = Uᴴ*Lᴴ*(U*Uᴴ)*L*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hv, Matrix.mul_one, Matrix.mul_assoc Uᴴ Lᴴ L]
  rw [negTwice, negTwice]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, lr_change,
    Matrix.mul_one, hu, ← hQ, ← hh]

theorem negTwice_scalar_bound_change {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (hu : Uᴴ*U = 1) (hv : U*Uᴴ = 1) (x : ℝ)
    (hx : ((x : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) - negTwice L).PosSemidef) :
    ((x : ℂ) • (1 : Matrix (κ × κ) (κ × κ) ℂ) - negTwice (Uᴴ*L*U)).PosSemidef := by
  have h := hx.conjTranspose_mul_mul_same (tensorChange U)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    tensorChange_iso U hu, negTwice_change _ _ hu hv] at h
  exact h

end CB5D
