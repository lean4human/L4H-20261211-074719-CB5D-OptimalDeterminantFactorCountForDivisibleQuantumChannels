import Determinant

open NormedSpace Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CB5D
namespace Sharp

variable {d : ℕ} (a b : Fin d)

/-- Caro and Graswald, arXiv:2009.06666v3, Examples 4.12 and 4.17.
Use their single matrix-unit jump. Only rows on the unaffected coordinates
and the population which decays are needed. -/
def jump : Channel d := fun x y =>
  let L : SmallMatrix d := Matrix.single a b 1
  let X := matrixUnit y
  (L * X * Lᴴ) x.1 x.2 - (Lᴴ * L * X + X * (Lᴴ * L)) x.1 x.2 / 2

lemma generator : IsGenerator (jump a b) := by
  refine ⟨0, Matrix.conjTranspose_zero, 1, fun _ => Matrix.single a b 1, ?_⟩
  intro x y
  simp only [Fin.sum_univ_one,Matrix.zero_mul,sub_self,Matrix.zero_apply,
    mul_zero,zero_add,jump]

lemma entry (x y : Index d) :
    jump a b x y =
      (if x=(a,a) then (1 : Channel d) (b,b) y else 0) -
      ((if x.1=b then (1 : Channel d) x y else 0) +
       (if x.2=b then (1 : Channel d) x y else 0)) / 2 := by
  have prod : ((Matrix.single a b (1:ℂ) : SmallMatrix d)ᴴ * Matrix.single a b 1) =
      Matrix.single b b 1 := by
    rw [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
  unfold jump
  dsimp only
  rw [prod,Matrix.conjTranspose_single,star_one,Matrix.add_apply]
  have le (X : SmallMatrix d) (i j r s : Fin d) :
      (Matrix.single r s (1:ℂ) * X) i j = if i=r then X s j else 0 := by
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,eq_comm]
  have ri (X : SmallMatrix d) (i j r s : Fin d) :
      (X * Matrix.single r s (1:ℂ)) i j = if j=s then X i r else 0 := by
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,eq_comm]
  rw [ri,le,le,ri]
  rcases x with ⟨i,j⟩
  simp only [matrixUnit,Matrix.one_apply,Prod.mk.injEq]
  grind

def stable (b : Fin d) (x : Index d) : Prop := x.1 ≠ b ∧ x.2 ≠ b

lemma row_stable (x y : Index d) (hx : stable b x) :
    jump a b x y = if x=(a,a) then (1 : Channel d) (b,b) y else 0 := by
  simp [entry,hx.1,hx.2]

lemma row_decay (hab : a ≠ b) (y : Index d) :
    jump a b (b,b) y = -(1 : Channel d) (b,b) y := by
  simp [entry,Ne.symm hab]

lemma determinant_ne : (exp (jump a b)).det ≠ 0 := by
  open scoped Matrix.Norms.Operator in
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_exp (jump a b))).ne_zero

lemma divisible : IsDivisible (exp (jump a b)) := by
  intro ε he
  refine ⟨[exp (jump a b)], ?_, ?_⟩
  · intro E h
    rw [List.mem_singleton] at h
    exact generatorExponential_iff.mpr ⟨_,generator a b,h⟩
  · intro u v
    simpa using he.le

end Sharp
end CB5D
end
