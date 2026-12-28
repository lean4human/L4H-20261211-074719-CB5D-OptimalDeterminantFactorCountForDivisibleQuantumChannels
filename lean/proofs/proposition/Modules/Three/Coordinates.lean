import Three.Components
import Three.Phases
open Matrix
noncomputable section
namespace ThreeAudit

def diag3 (x y z : ℝ) : Mat := diagonal ![(x:ℂ),(y:ℂ),(z:ℂ)]
def edge (C : Mat) (i j : Fin 3) := Complex.normSq (C i j) + Complex.normSq (C j i)
def diagonalCost (C : Mat) := ∑ i, Complex.normSq (C i i)
def rest (C : Mat) := edge C 0 1 + edge C 1 2 + diagonalCost C

theorem edge_nonneg (C : Mat) (i j : Fin 3) : 0 ≤ edge C i j :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem diag_nonneg (C : Mat) : 0 ≤ diagonalCost C :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem rest_nonneg (C : Mat) : 0 ≤ rest C := by
  unfold rest
  exact add_nonneg (add_nonneg (edge_nonneg ..) (edge_nonneg ..)) (diag_nonneg _)

theorem hs_entry (C : Mat) : hs C = ∑ i, ∑ j, Complex.normSq (C j i) := by
  simp only [hs,trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def,
    Fin.sum_univ_three,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem diag_dot (x y z : ℝ) (C : Mat) :
    dot (diag3 x y z) C = x*(C 0 0).re + y*(C 1 1).re + z*(C 2 2).re := by
  simp [diag3,dot,trace,diagonal_mul,Fin.sum_univ_three]

theorem diag_self (x y z : ℝ) :
    dot (diag3 x y z) (diag3 x y z) = x^2+y^2+z^2 := by
  rw [diag_dot]
  simp [diag3,pow_two]

theorem diag_herm (x y z : ℝ) : (diag3 x y z)ᴴ = diag3 x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

theorem offdiag_cost (C : Mat) (hc : Cᴴ=C) :
    dot C C = edge C 0 2 + rest C := by
  have e : dot C C = hs C := by rw [hs,hc]; rfl
  rw [e,hs_entry]
  simp only [edge,rest,diagonalCost,Fin.sum_univ_three]
  ring

lemma comm_entry (x y z : ℝ) (C : Mat) (i j : Fin 3) :
    (diag3 x y z*C-C*diag3 x y z) i j =
    (((![x,y,z] i-![x,y,z] j : ℝ) : ℂ)) * C i j := by
  simp only [diag3,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem difference_cost (x y z : ℝ) (C : Mat) :
    hs (diag3 x y z*C-C*diag3 x y z) =
    (x-z)^2*edge C 0 2 + (x-y)^2*edge C 0 1 + (y-z)^2*edge C 1 2 := by
  rw [hs_entry]
  simp only [comm_entry,Complex.normSq_mul,Complex.normSq_ofReal,Fin.sum_univ_three]
  simp [edge]
  ring

theorem diagonal_projection {x y z : ℝ} (hu : x^2+y^2+z^2=1) (C : Mat) :
    dot (diag3 x y z) C ^ 2 ≤ diagonalCost C := by
  rw [diag_dot]
  have eq : diagonalCost C - (x*(C 0 0).re + y*(C 1 1).re + z*(C 2 2).re)^2 =
      (x*(C 1 1).re-y*(C 0 0).re)^2+(y*(C 2 2).re-z*(C 1 1).re)^2+
      (z*(C 0 0).re-x*(C 2 2).re)^2+(C 0 0).im^2+(C 1 1).im^2+(C 2 2).im^2 := by
    simp only [diagonalCost,Fin.sum_univ_three,Complex.normSq_apply]
    linear_combination -((C 0 0).re^2+(C 1 1).re^2+(C 2 2).re^2)*hu
  apply sub_nonneg.mp
  rw [eq]
  positivity

theorem ordered_gaps {x y z : ℝ} (hu : x^2+y^2+z^2=1) (hs : x+y+z=0)
    (h1 : y ≤ x) (h2 : z ≤ y) :
    3/2 ≤ (x-z)^2 ∧ (x-z)^2+(x-y)^2+(y-z)^2=3 := by
  constructor
  · linarith only [hu,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      show (x+y+z)^2=0 by rw [hs];norm_num]
  · linarith only [hu,show (x+y+z)^2=0 by rw [hs];norm_num]

end ThreeAudit
