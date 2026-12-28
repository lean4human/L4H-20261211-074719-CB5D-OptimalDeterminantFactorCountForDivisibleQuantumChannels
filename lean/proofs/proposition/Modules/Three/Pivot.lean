import Three.Traces
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace ThreeAudit

def rot (B C : Mat) (a b : ℝ) : Mat := (a : ℂ) • B + (b : ℂ) • C
def dot (B C : Mat) : ℝ := (trace (B*C)).re

theorem norm_rot (B C : Mat) (a b : ℝ) :
    dot (rot B C a b) (rot B C a b) = a^2*dot B B + 2*a*b*dot B C + b^2*dot C C := by
  simp only [dot,rot,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,trace_mul_comm C B,smul_eq_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem rot_cont (B C : Mat) :
    Continuous (fun x : ℝ => rot B C (Real.cos x) (Real.sin x)) := by
  unfold rot
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)

private theorem cross {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : 0 ≤ x) (h : f x = -f 0) : ∃ t, f t = 0 := by
  rcases le_total (f 0) 0 with l|l
  · obtain ⟨t,_,ht⟩ := intermediate_value_Icc hx hf.continuousOn
      (show 0 ∈ Set.Icc (f 0) (f x) from ⟨l,by linarith⟩)
    exact ⟨t,ht⟩
  · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hx hf.continuousOn
      (show 0 ∈ Set.Icc (f x) (f 0) from ⟨by linarith,l⟩)
    exact ⟨t,ht⟩

theorem det_angle (B C : Mat) (hb : Bᴴ = B) (hc : Cᴴ = C) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ (rot B C a b).det = 0 := by
  let f := fun x : ℝ => (rot B C (Real.cos x) (Real.sin x)).det.re
  have hf : Continuous f := Complex.continuous_re.comp (rot_cont B C).matrix_det
  have h : f Real.pi = -f 0 := by
    norm_num [f,rot,Matrix.det_neg,pow_succ]
  obtain ⟨t,ht⟩ := cross hf Real.pi_pos.le h
  refine ⟨Real.cos t,Real.sin t,Real.cos_sq_add_sin_sq t,?_⟩
  let D := rot B C (Real.cos t) (Real.sin t)
  have hd : Dᴴ = D := by
    simp only [D,rot,conjTranspose_add,conjTranspose_smul,hb,hc,Complex.star_def,Complex.conj_ofReal]
  have hs : conj D.det = D.det := by
    change star D.det = _
    rw [← det_conjTranspose,hd]
  have hi := congrArg Complex.im hs
  rw [Complex.conj_im] at hi
  change D.det = 0
  apply Complex.ext
  · exact ht
  · rw [Complex.zero_im];linarith

theorem gram_angle (B C : Mat) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ dot (rot B C a b) (rot C (-B) a b) = 0 ∧
      dot (rot C (-B) a b) (rot C (-B) a b) ≤ dot (rot B C a b) (rot B C a b) := by
  let f := fun x : ℝ => dot (rot B C (Real.cos x) (Real.sin x))
    (rot C (-B) (Real.cos x) (Real.sin x))
  have hf : Continuous f :=
    Complex.continuous_re.comp ((rot_cont B C).matrix_mul (rot_cont C (-B))).matrix_trace
  have h : f (Real.pi/2) = -f 0 := by simp [f,dot,rot,trace_mul_comm C B]
  obtain ⟨t,ht⟩ := cross hf (by positivity : 0 ≤ Real.pi/2) h
  let a := Real.cos t
  let b := Real.sin t
  have u : a^2+b^2 = 1 := Real.cos_sq_add_sin_sq t
  change dot (rot B C a b) (rot C (-B) a b) = 0 at ht
  rcases le_total (dot (rot C (-B) a b) (rot C (-B) a b))
      (dot (rot B C a b) (rot B C a b)) with l|l
  · exact ⟨a,b,u,ht,l⟩
  have h1 : rot B C (-b) a = rot C (-B) a b := by simp [rot,add_comm]
  have h2 : rot C (-B) (-b) a = -rot B C a b := by simp [rot,add_comm]
  refine ⟨-b,a,by nlinarith [u],?_⟩
  rw [h1,h2]
  simp [dot,trace_mul_comm (rot C (-B) a b) (rot B C a b)] at ht l ⊢
  exact ⟨ht,l⟩

theorem ratio {U V a b : ℝ} (hu : 0 < U) (h : U/2 ≤ V) (hv : V ≤ U)
    (hab : a^2+b^2 = 1) : 0 < a^2*U+b^2*V ∧ b^2*U+a^2*V ≤ 2*(a^2*U+b^2*V) := by
  have l := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have r := mul_le_mul_of_nonneg_left hv (sq_nonneg a)
  constructor <;> linarith only [l,r,hu,congrArg (fun x => x*U) hab,
    mul_nonneg (sq_nonneg a) hu.le]

end ThreeAudit
