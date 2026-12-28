import Mathlib.Tactic
noncomputable section
namespace ThreeAudit

def plane (T D : ℝ) := T + Real.sqrt (T^2+D)
def enough (N M l : ℝ) : Prop :=
  M ≤ 9*N^2 ∨ (3*N/2 ≤ l ∧ 3*(M-l^2) ≤ (6*N-l)^2)

theorem roots (N M l E : ℝ) (hM : M = 9*N^2+4*E)
    (hl : 0 < E → 3*N/2+Real.sqrt (3*E) ≤ l) : enough N M l := by
  by_cases he : 0 < E
  · have he' := hl he
    have hb : Real.sqrt (3*E) ≤ l-3*N/2 := by linarith
    have h := (Real.sqrt_le_iff.mp hb).2
    exact .inr ⟨by linarith [Real.sqrt_nonneg (3*E)],by linarith⟩
  exact .inl (by linarith)

theorem amplitude {E g x : ℝ} (he : 0 < E) (hg : 0 ≤ g) (ha : E ≤ g*x) :
    Real.sqrt (3*E) ≤ g/2+3*x/2 := by
  have hx : 0 ≤ x := by
    by_contra! n
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hg n.le)) (he.trans_le ha)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [ha,sq_nonneg (g-3*x)]⟩

theorem principal_geometry {R v : ℝ} (hr : 3/2 ≤ R) (hv : 0 ≤ v) (hu : v ≤ 1/2) :
    R+3*v ≤ plane (R/2+v) (2*R*v) := by
  have h : R/2+2*v ≤ Real.sqrt ((R/2+v)^2+2*R*v) :=
    Real.le_sqrt_of_sq_le (by linarith only [mul_nonneg hv (show 0 ≤ R-3*v by linarith)])
  unfold plane
  linarith

theorem principal {N M l R v w E : ℝ} (hr : 3/2 ≤ R)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : v+w ≤ 1/2)
    (hn : N = 1+v+w) (hm : M = 9*N^2+4*E)
    (he : E ≤ (2*R-3)*(v-w)) (hl : plane (R/2+v) (2*R*v) ≤ l) :
    enough N M l := by
  apply roots N M l E hm
  intro pos
  have h := amplitude pos (by linarith : 0 ≤ 2*R-3) he
  linarith only [hl,h,hn,principal_geometry hr hv (by linarith)]

theorem singular_small {T v : ℝ} (ht : 1+v ≤ T) (hv : 0 ≤ v) (hm : v ≤ 2/3) :
    3*T/2+1/2+3*v/2 ≤ plane T (4*v) := by
  have h : T/2+1/2+3*v/2 ≤ Real.sqrt (T^2+4*v) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_nonneg hv (show 0 ≤ 2-3*v by linarith),ht,sq_nonneg (T-1-v)]
  unfold plane
  linarith

theorem singular_large {T v : ℝ} (ht : 1+v ≤ T) (hv : 2/3 ≤ v) (hm : v ≤ 10/3) :
    3*T/2+1+3*v/4 ≤ plane T (4*v) := by
  have h : T/2+1+3*v/4 ≤ Real.sqrt (T^2+4*v) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hm),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2+3*v by linarith),sq_nonneg (T-1-v)]
  unfold plane
  linarith

theorem singular {N M l T v w E : ℝ} (ht : 1+v ≤ T) (hv : 0 ≤ v) (hu : v ≤ 10/3)
    (hw : 0 ≤ w) (hn : N = T+w) (hm : M = 9*N^2+4*E)
    (he : E ≤ v-2*w) (hl : plane T (4*v) ≤ l) : enough N M l := by
  apply roots N M l E hm
  intro pos
  rcases le_total v (2/3) with small|large
  · have h := amplitude pos (show (0:ℝ) ≤ 1 by norm_num) (show E ≤ 1*(v-w) by linarith)
    linarith only [h,hn,hl,singular_small ht hv small]
  · have h := amplitude pos (show (0:ℝ) ≤ 2 by norm_num)
      (show E ≤ 2*((v-2*w)/2) by linarith)
    linarith only [h,hn,hl,singular_large ht large hu]

end ThreeAudit
