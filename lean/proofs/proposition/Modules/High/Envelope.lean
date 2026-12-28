import High.Vertex
open Matrix General4
noncomputable section
namespace Residual

def closeRange (h n e : ℝ) : Prop :=
    (h=8 ∧ e ≤ 297/1000*n) ∨ (10 ≤ h ∧ e ≤ 3*n/10)

theorem slopes {h n t U T Z l₀ e δ : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ δ)
    (ht : t ≤ n) (ht' : t ≤ Z+n-T) (ht0 : 0 ≤ T) (htn : T ≤ n)
    (hu : U^2+2*T*U=T^2-Z^2) (hl : l₀=2*T+U)
    (range : closeRange h (n+δ) (e+δ)) :
    ∃ α : ℝ,
      α*n ≤ 2*h^2*n-2*h*vertex h n l₀-(h-3)*(8*n+4*t) ∧
      0 ≤ α*(n+δ)-3*h*(h-3)*(e+δ) ∧
      0 ≤ -α+3*h*(h-3)+18-3*h-h^2/(h-2) := by
  rcases range with ⟨rfl,hr⟩|⟨hh,hr⟩
  · obtain ⟨b,c⟩ := eight_coefficients (add_nonneg hn hd) hr
    exact ⟨eightSlope,eight_slope hn ht0 htn (W:=T+U) (by linarith only [hu]) ht' ht
      (by linarith only [hl]),by linarith only [b],by linarith only [c]⟩
  · let α := 2*h^2 - 2*h*(5/2) - 12*(h-3)
    have htop : T+U ≤ 3*T/2 :=
      le_of_sq_le_sq (by linarith only [hu,sq_nonneg T,sq_nonneg Z]) (by positivity)
    have cap : vertex h n l₀ ≤ 5/2*n := by
      unfold vertex
      refine max_le (by linarith only [hl,htop,htn]) ?_
      exact (div_le_iff₀ (by linarith : 0 < h-2)).mpr
        (by linarith only [mul_le_mul_of_nonneg_right hh hn,hn])
    have r := large_coefficients (h:=h) (c:=5/2) hh (add_nonneg hn hd) hr
      (by norm_num) le_rfl
    refine ⟨α,?_,r⟩
    unfold α
    linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ h by linarith),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ h-3 by linarith)]

theorem advance {h n t U T Z X l₀ e δ l m M M₀ : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ δ)
    (ht : t ≤ n) (ht' : t ≤ Z+n-T) (ht0 : 0 ≤ T) (htn : T ≤ n)
    (hu : U^2+2*T*U=T^2-Z^2) (hl : l₀=2*T+U)
    (hm : 1 ≤ m) (hh : h = 2*m+4) (hb : (m+2)*n = (m+2)*T + m*X)
    (hx : 0 ≤ X) (hu0 : 0 ≤ U) (htu : Z+U ≤ T)
    (hmom : M₀-l₀^2 ≤ 2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2)
    (hstep : M ≤ M₀ + (3*h*e+8*n+4*t)*δ+(h+6)*δ^2)
    (range : closeRange h (n+δ) (e+δ)) (hcomp : l₀ ≤ l) :
    0 ≤ budget h (n+δ) l M := by
  have high : 4 ≤ h := by linarith
  obtain ⟨α,hs,c,d⟩ := slopes hn hd ht ht' ht0 htn hu hl range
  have b := base hm hh hb hl hx hu0 htu hu hmom
  have p := perturbation high (floor_mono n l₀ δ high hd) (floor_lower n l₀ high) hd hs hstep
  exact (add_nonneg (add_nonneg b (mul_nonneg c hd)) (mul_nonneg d (sq_nonneg δ))).trans
    (p.trans (floor_min high hcomp))

variable {n ι κ : Type} [Fintype n] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P Q : Matrix n (κ ⊕ ι) ℂ}

theorem frame_mass (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) (D : M κ) (E : M ι) :
    hs (frame P Q (split D E)) = hs D + hs E := by
  change (pair (frame P Q (split D E)) (frame P Q (split D E))).re = (pair D D).re + (pair E E).re
  rw [frame_pair hp hq,split_pair,Complex.add_re]

theorem witness_bound (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) (D : M κ) (E : M ι)
    (i : ι) (r s : ℂ) (hi : E i i = 0) (he : trace E = 0)
    {L F : M n} (hl : L = frame P Q (split D (model i r s)))
    (hf : F = frame P Q (split (0 : M κ) E)) (htr : trace (L*F) = 0)
    {h m T Z U X l : ℝ} (hm : 1 ≤ m) (hh : h = 2*m+4)
    (hb : (m+2)*hs L = (m+2)*T + m*X)
    (ht0 : 0 ≤ T) (hx : 0 ≤ X) (hu0 : 0 ≤ U) (htu : Z+U ≤ T)
    (hu : U^2+2*T*U=T^2-Z^2)
    (ht : ‖trace (L*L)‖ ≤ Z+hs L-T)
    (hmom : moments h L-(2*T+U)^2 ≤ 2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2)
    (range : closeRange h (hs (L+F)) (hs (L+F)-hs D)) (hcomp : 2*T+U ≤ l) :
    0 ≤ budget h (hs (L+F)) l (moments h (L+F)) := by
  have add : L+F = frame P Q (split D (model i r s+E)) := by
    rw [hl,hf]
    simp only [frame,← Matrix.add_mul,← Matrix.mul_add,split,fromBlocks_add,add_zero]
  have hL : hs L = hs D + hs (model i r s) := by rw [hl,frame_mass hp hq]
  have hN : hs (L+F) = hs L + hs E := by
    rw [add,frame_mass hp hq,hL,orthogonal_sum _ _ (diagonal_pair E i r s hi he),add_assoc]
  have hTN : T ≤ hs L := by
    apply le_of_mul_le_mul_left _ (show 0 < m+2 by linarith)
    linarith only [hb,mul_nonneg (show 0 ≤ m by linarith) hx]
  rw [hN,show hs L+hs E-hs D=hs (model i r s)+hs E by linarith only [hL]] at range
  rw [hN]
  exact advance (hs_pos L) (hs_pos E) (square_trace L) ht ht0 hTN hu rfl hm hh hb hx hu0 htu
    hmom (split_step hp hq D E i r s hi he hl hf htr h (by linarith)) range hcomp

end Residual
