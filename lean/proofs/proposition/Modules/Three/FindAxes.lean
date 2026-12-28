import Three.Selected
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace ThreeAudit

theorem components_of (L : Mat) (ht : trace L = 0) :
    ∃ B C : Mat, Bᴴ=B ∧ Cᴴ=C ∧ trace B=0 ∧ trace C=0 ∧ jump B C=L := by
  refine ⟨(1/2:ℂ) • (L+Lᴴ),(-Complex.I/2) • (L-Lᴴ),?_,?_,?_,?_,?_⟩
  · simp [add_comm]
  · rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      ← neg_sub L Lᴴ,smul_neg,← neg_smul]
    simp [neg_div]
  · simp [ht]
  · simp [ht]
  · rw [jump,smul_smul,show Complex.I * (-Complex.I / 2) = (1/2:ℂ) by
      rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg],← smul_add,
      show L+Lᴴ+(L-Lᴴ)=(2:ℂ) • L by rw [two_smul]; abel,smul_smul]
    norm_num

theorem rot_herm {B C : Mat} (hb : Bᴴ=B) (hc : Cᴴ=C) (a b : ℝ) :
    (rot B C a b)ᴴ = rot B C a b := by
  simp [rot,hb,hc]

theorem rot_trace {B C : Mat} (hb : trace B=0) (hc : trace C=0) (a b : ℝ) :
    trace (rot B C a b) = 0 := by simp [rot,hb,hc]

theorem rot_apply (B C : Mat) (a b : ℝ) :
    jump (rot B C a b) (rot C (-B) a b) = ((a:ℂ)-b*Complex.I) • jump B C := by
  ext i j
  simp only [jump,rot,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination (b:ℂ)*C i j * Complex.I_mul_I

theorem rot_unit {a b : ℝ} (h : a^2+b^2=1) : (a:ℂ)-b*Complex.I ≠ 0 := by
  intro e
  have p := congrArg Complex.re e
  have q := congrArg Complex.im e
  simp at p q
  norm_num [p,q] at h

theorem positive_mass {L : Mat} (h : L ≠ 0) : 0 < hs L := by
  rw [hs_entry]
  obtain ⟨i,j,hij⟩ : ∃ i j, L i j ≠ 0 := by
    by_contra! e
    exact h (Matrix.ext e)
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨j,mem_univ _,?_⟩
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hij⟩

def GoodAxes (B C : Mat) : Prop :=
  (dot B C = 0 ∧ dot C C ≤ dot B B / 2) ∨ (B.det = 0 ∧ dot C C ≤ 2*dot B B)

theorem find_axes (L : Mat) (ht : trace L=0) (hn : L≠0) :
    ∃ (w : ℂ) (B C : Mat), w≠0 ∧ Bᴴ=B ∧ Cᴴ=C ∧ trace B=0 ∧ trace C=0 ∧
      jump B C = w • L ∧ 0 < dot B B ∧ GoodAxes B C := by
  obtain ⟨X,Y,hx,hy,tx,ty,e⟩ := components_of L ht
  obtain ⟨a,b,u,o,v⟩ := gram_angle X Y
  let B := rot X Y a b
  let C := rot Y (-X) a b
  let w := (a:ℂ)-b*Complex.I
  have hw : w ≠ 0 := rot_unit u
  have j : jump B C = w • L := (rot_apply X Y a b).trans (by rw [e])
  have hb : Bᴴ=B := rot_herm hx hy a b
  have hc : Cᴴ=C := rot_herm hy (by simp [hx]) a b
  have tb : trace B=0 := rot_trace tx ty a b
  have tc : trace C=0 := rot_trace ty (by simp [tx]) a b
  have pos : 0 < dot B B := by
    have l := positive_mass (show jump B C ≠ 0 by rw [j]; exact smul_ne_zero hw hn)
    rw [hs,jump_norm B C hb hc,Complex.ofReal_re] at l
    change dot C C ≤ dot B B at v
    linarith
  rcases le_total (dot C C) (dot B B/2) with small|large
  · exact ⟨w,B,C,hw,hb,hc,tb,tc,j,pos,.inl ⟨o,small⟩⟩
  obtain ⟨r,s,t,d⟩ := det_angle B C hb hc
  refine ⟨((r:ℂ)-s*Complex.I)*w,rot B C r s,rot C (-B) r s,mul_ne_zero (rot_unit t) hw,
    rot_herm hb hc r s,rot_herm hc (by simp [hb]) r s,rot_trace tb tc r s,
    rot_trace tc (by simp [tb]) r s,by rw [rot_apply,j,mul_smul],?_⟩
  have h := ratio pos large v t
  change dot B C = 0 at o
  have inv : dot C (-B) = 0 := by simp [dot,trace_mul_comm C B,show (trace (B*C)).re=0 from o]
  have neg : dot (-B) (-B) = dot B B := by simp [dot]
  refine ⟨?_,.inr ⟨d,?_⟩⟩
  · rw [norm_rot,o]; linarith only [h.1]
  · rw [norm_rot C (-B) r s,norm_rot B C r s,neg,o,inv]; linarith only [h.2]

end ThreeAudit
