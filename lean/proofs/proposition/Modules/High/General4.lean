import Mathlib

namespace General4

def quadratic (h n x : ℝ) := (h*n-x)^2 + (h-3)*x^2

def budget (h n x m : ℝ) := quadratic h n x - (h-3)*m

theorem base_variance {m t z u x : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (htu : z+u ≤ t) (hu : u^2+2*t*u=t^2-z^2) :
    m*(2*m-1)*(x-z)^2 ≤
      (2*m*(t+x)+2*t-u)^2 -
        (2*m+1)*(2*m*(t+x)^2 - m*(x-z)^2 + 2*t^2 + 2*z^2 + u^2) := by
  have identity :
      (2*m*(t+x)+2*t-u)^2 -
        (2*m+1)*(2*m*(t+x)^2 - m*(x-z)^2 + 2*t^2 + 2*z^2 + u^2) =
      m*(2*m-1)*(x-z)^2 + 4*m*(t-z-u)*x + 2*u^2 := by
    linear_combination -(2*m+2)*hu
  rw [identity]
  have hm0 : 0 ≤ m := by linarith
  have ht0 : 0 ≤ t-z-u := by linarith
  have hp : 0 ≤ 4*m*(t-z-u)*x := by positivity
  linarith only [hp, sq_nonneg u]

theorem floor_cost {m t z x f : ℝ} (hm : 1 ≤ m) (hzt : z ≤ t)
    (hf : 0 ≤ f) (hcap : (m+1)*f ≤ m*(x-t)) :
    (2*m+2)*f^2 ≤ m*(2*m-1)*(x-z)^2 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m+1 := by positivity
  have hxt : 0 ≤ x-t := by
    apply (mul_le_mul_iff_of_pos_left hm0).mp
    simpa only [mul_zero] using (mul_nonneg hm1.le hf).trans hcap
  have hxz : 0 ≤ x-z := by linarith
  have hs : ((m+1)*f)^2 ≤ (m*(x-z))^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact hcap.trans (mul_le_mul_of_nonneg_left (by linarith) hm0.le)
  have hscale : 2*m ≤ (2*m-1)*(m+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 2*m+1 by positivity)]
  apply (mul_le_mul_iff_of_pos_left hm1).mp
  calc
    (m+1)*((2*m+2)*f^2) = 2*((m+1)*f)^2 := by ring
    _ ≤ 2*(m*(x-z))^2 := by gcongr
    _ = (2*m)*(m*(x-z)^2) := by ring
    _ ≤ ((2*m-1)*(m+1))*(m*(x-z)^2) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = (m+1)*(m*(2*m-1)*(x-z)^2) := by ring

theorem translating_minimum {h n x y δ : ℝ} (hh : 2 < h) (hxy : x ≤ y)
    (hfloor : h*n ≤ (h-2)*x) :
    (2*h^2*n-2*h*x)*δ + (h^2-h^2/(h-2))*δ^2 ≤
      quadratic h (n+δ) y - quadratic h n x := by
  have hd : h-2 ≠ 0 := by linarith
  have expansion :
      (h-2)*(quadratic h (n+δ) y-quadratic h n x -
        (2*h^2*n-2*h*x)*δ - (h^2-h^2/(h-2))*δ^2) =
      ((h-2)*(y-x)-h*δ)^2 + 2*(h-2)*((h-2)*x-h*n)*(y-x) := by
    unfold quadratic
    field_simp
    ring
  have rhs_nonneg : 0 ≤ ((h-2)*(y-x)-h*δ)^2+2*(h-2)*((h-2)*x-h*n)*(y-x) := by
    have := sub_nonneg.mpr hxy
    have := sub_nonneg.mpr hfloor
    have : 0 ≤ h-2 := by linarith
    positivity
  rw [← expansion] at rhs_nonneg
  have := nonneg_of_mul_nonneg_right rhs_nonneg (show 0 < h-2 by linarith)
  linarith

theorem perturbation {h n x y δ e t m m₀ α : ℝ} (hh : 4 ≤ h) (hxy : x ≤ y)
    (hfloor : h*n ≤ (h-2)*x) (hd : 0 ≤ δ)
    (hslope : α*n ≤ 2*h^2*n-2*h*x-(h-3)*(8*n+4*t))
    (hm : m ≤ m₀ + (3*h*e+8*n+4*t)*δ + (h+6)*δ^2) :
    budget h n x m₀ + (α*(n+δ)-3*h*(h-3)*(e+δ))*δ +
      (-α+3*h*(h-3)+18-3*h-h^2/(h-2))*δ^2 ≤ budget h (n+δ) y m := by
  have hshift := translating_minimum (show 2 < h by linarith) hxy hfloor (δ := δ)
  have hm' := mul_nonneg (show 0 ≤ h-3 by linarith) (sub_nonneg.mpr hm)
  have hslope' := mul_nonneg hd (sub_nonneg.mpr hslope)
  unfold budget
  nlinarith only [hshift, hm', hslope']

theorem large_coefficients {h n e c : ℝ} (hh : 10 ≤ h) (hn : 0 ≤ n)
    (he : e ≤ 3*n/10) (hc : 0 ≤ c) (hcu : c ≤ 5/2) :
    let α := 2*h^2 - 2*h*c - 12*(h-3)
    0 ≤ α*n-3*h*(h-3)*e ∧ 0 ≤ -α+3*h*(h-3)+18-3*h-h^2/(h-2) := by
  intro α
  have hh3 : 0 ≤ h-3 := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hcomparison : 0 ≤ (11/10 : ℝ)*h^2-(143/10)*h+36 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (11/10 : ℝ)*(h+10)-143/10 by linarith)]
  have hα : (9/10 : ℝ)*h*(h-3) ≤ α := by
    dsimp only [α]
    nlinarith only [mul_nonneg hh0 (sub_nonneg.mpr hcu), hcomparison]
  constructor
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr hα),
      mul_nonneg (mul_nonneg hh0 hh3) (sub_nonneg.mpr he)]
  · have hden : h^2/(h-2) ≤ h^2/2 :=
      div_le_div_of_nonneg_left (sq_nonneg h) (by norm_num) (by linarith)
    dsimp only [α]
    nlinarith only [hden, mul_nonneg hh0 hc,
      mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+10 by linarith)]

noncomputable def eightSlope := 72-2*Real.sqrt 328

theorem eight_coefficients {n e : ℝ} (hn : 0 ≤ n) (he : e ≤ (297/1000)*n) :
    0 ≤ eightSlope*n-120*e ∧ 0 ≤ -eightSlope+120+18-3*8-(8:ℝ)^2/(8-2) := by
  have hu : Real.sqrt 328 ≤ 453/25 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlow : (891/25 : ℝ) ≤ eightSlope := by unfold eightSlope; linarith only [hu]
  have hup : eightSlope ≤ 72 := by unfold eightSlope; linarith [Real.sqrt_nonneg 328]
  constructor
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr hlow), he]
  · linarith only [hup]

theorem eight_outer {m : ℝ} (hm : m ≤ 8*((703/1000 : ℝ)^2+(297/1000)^2)+6) :
    6*m ≤ 64 := by linarith only [hm]


end General4
