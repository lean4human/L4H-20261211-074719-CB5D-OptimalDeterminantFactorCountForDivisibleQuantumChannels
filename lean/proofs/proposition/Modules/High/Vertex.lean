import High.General4
import High.Frame
open Matrix General4
noncomputable section
namespace Residual
def vertex (h N l₀ : ℝ) : ℝ := max l₀ (h*N/(h-2))

theorem floor_lower {h : ℝ} (N l₀ : ℝ) (hh : 4 ≤ h) :
    h*N ≤ (h-2)*vertex h N l₀ := by
  rw [mul_comm (h-2)]
  exact (div_le_iff₀ (by linarith : 0 < h-2)).mp (le_max_right l₀ (h*N/(h-2)))

theorem floor_mono {h : ℝ} (N l₀ δ : ℝ) (hh : 4 ≤ h) (hd : 0 ≤ δ) :
    vertex h N l₀ ≤ vertex h (N+δ) l₀ := by
  have hp : 0 ≤ h := by linarith
  have ht : 0 < h-2 := by linarith
  unfold vertex
  gcongr
  linarith

theorem floor_min {h N l₀ l m : ℝ} (hh : 4 ≤ h) (hl : l₀ ≤ l) :
    budget h N (vertex h N l₀) m ≤ budget h N l m := by
  unfold vertex
  rcases le_total (h*N/(h-2)) l₀ with e|e
  · rw [max_eq_left e]
    have a := (div_le_iff₀ (by linarith : 0 < h-2)).mp e
    unfold budget quadratic
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr a),
      mul_nonneg (show 0 ≤ h-2 by linarith) (sq_nonneg (l-l₀))]
  · rw [max_eq_right e]
    let c := h*N/(h-2)
    have hpos : 0 < h-2 := by linarith
    have a : (h-2)*c = h*N := by unfold c;field_simp
    change budget h N c m ≤ _
    unfold budget quadratic
    linarith only [congrArg (fun x => x*(l-c)) a,
      mul_nonneg (show 0 ≤ h-2 by linarith) (sq_nonneg (l-c))]

theorem base {h N l₀ M m T Z U X : ℝ} (hm : 1 ≤ m)
    (hh : h = 2*m+4) (hn : (m+2)*N = (m+2)*T + m*X)
    (hl : l₀ = 2*T+U) (hx : 0 ≤ X) (hu0 : 0 ≤ U)
    (htu : Z+U ≤ T) (hu : U^2+2*T*U=T^2-Z^2)
    (hmom : M-l₀^2 ≤ 2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2) :
    0 ≤ budget h N (vertex h N l₀) M := by
  have hb : m*(2*m-1)*(X-Z)^2 ≤ budget h N l₀ M := by
    rw [budget,quadratic,hh]
    have e : (2*m+4)*N-l₀=2*m*(T+X)+2*T-U := by linarith only [hl,hn]
    rw [e]
    linarith only [base_variance hm hx htu hu,
      mul_le_mul_of_nonneg_left hmom (show 0 ≤ 2*m+1 by linarith)]
  unfold vertex
  rcases le_total (h*N/(h-2)) l₀ with e|e
  · rw [max_eq_left e]
    exact le_trans (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) hb
  rw [max_eq_right e]
  let q := h*N/(h-2)
  have hh0 : 0 < h-2 := by linarith
  have hq : (h-2)*q = h*N := by unfold q; field_simp
  have cap : (m+1)*(q-l₀) ≤ m*(X-T) := by
    rw [hh] at hq
    linarith only [hq,hn,hl,congrArg (fun x => m*x) hl,
      mul_nonneg (show 0 ≤ m+1 by linarith) hu0]
  have lose := floor_cost hm (show Z ≤ T by linarith) (sub_nonneg.mpr e) cap
  have delta : budget h N l₀ M - budget h N q M = (2*m+2)*(q-l₀)^2 := by
    unfold budget quadratic
    rw [hh] at hq ⊢
    linear_combination -2*(q-l₀)*hq
  change 0 ≤ budget h N q M
  change (2*m+2)*(q-l₀)^2 ≤ _ at lose
  linarith only [delta,lose,hb]

theorem eight_slope {n T Z W t U : ℝ} (hn : 0 ≤ n)
    (ht : 0 ≤ T) (hu : T ≤ n) (hs : W^2 = 2*T^2-Z^2)
    (htrace : t ≤ Z+n-T) (htn : t ≤ n) (hU : U = T+W) :
    eightSlope*n ≤ 2*8^2*n-2*8*vertex 8 n U-(8-3)*(8*n+4*t) := by
  have sr : (Real.sqrt 328)^2 = 328 := Real.sq_sqrt (by norm_num)
  have rs : 18 ≤ Real.sqrt 328 := by nlinarith [Real.sqrt_nonneg 328]
  have top : 16*W+20*Z ≤ 2*Real.sqrt 328*T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [hs,sq_nonneg (20*W-16*Z),congrArg (fun x => x*T^2) sr]
  unfold vertex eightSlope
  rcases le_total (8*n/(8-2)) U with a|a
  · rw [max_eq_left a]
    linarith only [htrace,top,hU,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ Real.sqrt 328-2 by linarith)]
  · rw [max_eq_right a]
    linarith only [htn,mul_le_mul_of_nonneg_right rs hn,hn]

end Residual
