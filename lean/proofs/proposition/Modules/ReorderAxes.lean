import MixAxes
import HighInput
open Matrix Residual
open scoped ComplexConjugate
noncomputable section
namespace HighAudit
variable {d m : ℕ}
abbrev Tail (m : ℕ) := Unit ⊕ Fin m
abbrev Cut (m : ℕ) := Unit ⊕ Tail m
def first (m : ℕ) : Block m := .inl 0
def pivot (m : ℕ) : Tail m := .inl ()
def rest (m : ℕ) : Tail m → Block m
  | .inl _ => .inl 1
  | .inr k => .inr k
def order (m : ℕ) : Cut m ≃ Block m where
  toFun := Sum.elim (fun _ => first m) (rest m)
  invFun := Sum.elim (fun i => if i=0 then .inl () else .inr (pivot m)) (fun k => .inr (.inr k))
  left_inv := by
    intro i
    rcases i with ⟨⟩|(_|k) <;> rfl
  right_inv := by
    rintro (i|j)
    · fin_cases i <;> rfl
    · rfl

def columns (U : Axes d m) := U.submatrix id (order m)
def perm (R : Square (Block m)) := R.submatrix (order m) (order m)
def single (p : ℝ) : Square Unit := fun _ _ => (Real.sqrt p:ℂ)
def resid (R : Square (Block m)) (s : ℂ) :=
  (R-base R s).submatrix (rest m) (rest m)

theorem single_hs (p : ℝ) (hp : 0 ≤ p) : hs (single p)=p := by
  rw [hs_sum]
  simp [single,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt hp]

theorem columns_iso (U : Axes d m) (h : Uᴴ*U=1) :
    (columns U)ᴴ*columns U=1 := by
  change Uᴴ.submatrix (order m) id * U.submatrix id (order m) = _
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,h,submatrix_one_equiv]

theorem unperm (U V : Axes d m) (R : Square (Block m)) :
    frame (columns U) (columns V) (perm R) = frame U V R := by
  change U.submatrix id (order m)*R.submatrix (order m) (order m) *
    Vᴴ.submatrix (order m) id = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

theorem tail_diag (R : Square (Block m)) (s : ℂ) :
    resid R s (pivot m) (pivot m) = 0 := by
  change R _ _ - R _ _ = _
  exact sub_self _

theorem tail_trace (R : Square (Block m)) (s : ℂ) :
    trace (resid R s) = trace (R.toBlocks₂₂-s • (1 : Square (Fin m))) := by
  have a : trace (resid R s) = resid R s (pivot m) (pivot m) +
      ∑ k : Fin m, resid R s (.inr k) (.inr k) := by
    simp [trace,Tail,Fintype.sum_sum_type,pivot]
  rw [a,tail_diag,zero_add]
  rfl

def RowCol (R : Square (Block m)) (p : ℝ) : Prop :=
  (∀ i, R i (first m) = if i=first m then (Real.sqrt p:ℂ) else 0) ∧
  (∀ i, R (first m) i = if i=first m then (Real.sqrt p:ℂ) else 0)

theorem rows (R : Square (Block m)) (p : ℝ)
    (h : let e := Pi.single (first m) (1 : ℂ)
         R *ᵥ e = Real.sqrt p • e ∧ Rᴴ *ᵥ e = Real.sqrt p • e) :
    RowCol R p := by
  dsimp only at h
  obtain ⟨a,b⟩ := h
  rw [mulVec_single_one] at a b
  constructor
  · intro i
    have t := congrFun a i
    by_cases e : i=first m <;> simpa [Pi.single_apply,e] using t
  intro i
  have t := congrArg (fun x : Block m → ℂ => conj (x i)) b
  by_cases e : i=first m <;> simpa [Pi.single_apply,e,Matrix.col,Complex.real_smul] using t

theorem perm_base (R : Square (Block m)) (s : ℂ) (p : ℝ) (a : RowCol R p) :
    perm (base R s) =
      split (single p) (model (pivot m) (R (.inl 1) (.inl 1)) s) := by
  obtain ⟨u,v⟩ := a
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact (u (first m)).trans (ite_eq_left rfl)
  · rcases j with j|j
    · exact (v (.inl 1)).trans (ite_eq_right (by simp [first]))
    · rfl
  · rcases i with i|i
    · exact (u (.inl 1)).trans (ite_eq_right (by simp [first]))
    · rfl
  · rcases i with i|i <;> rcases j with j|j <;>
      simp [perm,order,base,rest,pivot,split,model,diagonal_apply,Matrix.one_apply,toBlocks₁₁]

theorem perm_resid (R : Square (Block m)) (s : ℂ) (p : ℝ) (a : RowCol R p) :
    perm (R-base R s) = split (0 : Square Unit) (resid R s) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact sub_self _
  · rcases j with j|j
    · exact sub_self _
    · change R (first m) (.inr j) - 0 = 0
      rw [a.2,ite_eq_right (by simp [first]),sub_zero]
  · rcases i with i|i
    · exact sub_self _
    · change R (.inr i) (first m) - 0 = 0
      rw [a.1,ite_eq_right (by simp [first]),sub_zero]
  · rfl

end HighAudit
