import Three.SortedAxes
open Matrix
noncomputable section
namespace ThreeAudit

theorem scale_dot (B C : Mat) (r : ℝ) :
    dot ((r:ℂ) • B) ((r:ℂ) • C) = r^2*dot B C := by
  rw [dot,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  simp [dot,Complex.mul_re,pow_two,mul_assoc]

theorem normed_axes (L : Mat) (ht : trace L=0) (hn : L≠0) :
    ∃ (w : ℂ) (B C : Mat), w≠0 ∧ Bᴴ=B ∧ Cᴴ=C ∧ trace B=0 ∧ trace C=0 ∧
      jump B C = w • L ∧ dot B B = 1 ∧ GoodAxes B C := by
  obtain ⟨v,B,C,hv,hb,hc,tb,tc,j,p,g⟩ := find_axes L ht hn
  let r := (Real.sqrt (dot B B))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have h : r^2 * dot B B = 1 := by
    rw [show r=(Real.sqrt (dot B B))⁻¹ from rfl,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  refine ⟨(r:ℂ)*v,(r:ℂ) • B,(r:ℂ) • C,mul_ne_zero (by exact_mod_cast hr.ne') hv,
    by simp [hb],by simp [hc],by simp [tb],by simp [tc],?_,by rw [scale_dot,h],?_⟩
  · rw [mul_smul,← j,jump,jump,smul_add,smul_comm Complex.I]
  rcases g with ⟨o,a⟩|⟨d,a⟩
  · left
    rw [scale_dot,scale_dot,scale_dot,o,mul_zero]
    exact ⟨rfl,by linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r)]⟩
  · right
    rw [det_smul,d,mul_zero,scale_dot,scale_dot]
    exact ⟨rfl,by linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r)]⟩

theorem basis_trace {U : Mat} (h : U*Uᴴ=1) (B : Mat) :
    trace (Uᴴ*B*U) = trace B := by
  rw [trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem basis_dot {U : Mat} (h : U*Uᴴ=1) (B C : Mat) :
    dot (Uᴴ*B*U) (Uᴴ*C*U) = dot B C := by
  have e : Uᴴ*B*U*(Uᴴ*C*U) = Uᴴ*(B*C)*U := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ * B) U Uᴴ,h,
      Matrix.mul_one,Matrix.mul_assoc Uᴴ B C]
  rw [dot,e,basis_trace h];rfl

def Branch (x y z : ℝ) (C : Mat) : Prop :=
  (dot (diag3 x y z) C = 0 ∧ dot C C ≤ 1/2) ∨ (y = 0 ∧ dot C C ≤ 2)

theorem choose_phase (L : Mat) (ht : trace L=0) (hn : L≠0) :
    ∃ (w : ℂ) (U : Mat) (x y z : ℝ) (C : Mat), w≠0 ∧ U*Uᴴ=1 ∧ Uᴴ*U=1 ∧
      Cᴴ=C ∧ trace C=0 ∧ x+y+z=0 ∧ x^2+y^2+z^2=1 ∧ y ≤ x ∧ z ≤ y ∧
      jump (diag3 x y z) C = Uᴴ*(w • L)*U ∧ Branch x y z C := by
  obtain ⟨w,B,C,hw,hb,hc,tb,tc,j,o,g⟩ := normed_axes L ht hn
  obtain ⟨U,x,y,z,hU,hV,a,b,d⟩ := sorted_diagonal B hb
  have s : x+y+z=0 := by
    have t := basis_trace hU B
    rw [d,tb] at t
    simpa [diag3,trace_diagonal,Fin.sum_univ_three,← Complex.ofReal_add] using t
  have n : x^2+y^2+z^2=1 := by rw [← diag_self,← d,basis_dot hU,o]
  refine ⟨w,U,x,y,z,Uᴴ*C*U,hw,hU,hV,?_,(basis_trace hU C).trans tc,s,n,a,b,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hc,Matrix.mul_assoc]
  · rw [← j,← d,jump,jump,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rcases g with ⟨r,v⟩|⟨r,v⟩
  · left
    rw [← d,basis_dot hU,basis_dot hU]
    exact ⟨r,by linarith⟩
  · right
    rw [basis_dot hU]
    refine ⟨diag_zero_mid x y z s a b ?_,by linarith⟩
    rw [← d,det_mul,det_mul,r,mul_zero,zero_mul]

end ThreeAudit
