import Three.Spectrum
open Matrix Finset
noncomputable section
namespace ThreeAudit

theorem moment_cap {x y z : ℝ} (hu : x^2+y^2+z^2=1)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C)=0) :
    moment (jump (diag3 x y z) C) ≤ 12*(1+dot C C)^2 := by
  have m := jump_excess _ _ (diag_herm x y z) hc ht
  have hd := diagonal_projection hu C
  rw [diag_self,hu,difference_cost] at m
  have h1 : (x-y)^2 ≤ 2 := by linarith only [hu,sq_nonneg (x+y),sq_nonneg z]
  have h2 : (x-z)^2 ≤ 2 := by linarith only [hu,sq_nonneg (x+z),sq_nonneg y]
  have h3 : (y-z)^2 ≤ 2 := by linarith only [hu,sq_nonneg (y+z),sq_nonneg x]
  have hn := offdiag_cost C hc
  unfold rest at hn
  linarith only [m,hd,hn,diag_nonneg C,sq_nonneg (1-dot C C),
    sq_nonneg (1+dot C C),
    mul_le_mul_of_nonneg_right h1 (edge_nonneg C 0 1),
    mul_le_mul_of_nonneg_right h2 (edge_nonneg C 0 2),
    mul_le_mul_of_nonneg_right h3 (edge_nonneg C 1 2)]

theorem compression_monotone {T D t : ℝ} (ht : 0 ≤ t) (hb : t ≤ T) :
    plane t D ≤ plane T D := by
  unfold plane
  exact add_le_add hb (Real.sqrt_le_sqrt
    (add_le_add_left (pow_le_pow_left₀ ht hb 2) _))

def PhaseCase (x y z : ℝ) (C : Mat) (l : ℝ) : Prop :=
  (dot (diag3 x y z) C = 0 ∧ dot C C ≤ 1/2 ∧
    plane ((x-z)^2/2+edge C 0 2) (2*(x-z)^2*edge C 0 2) ≤ l) ∨
  (y = 0 ∧ dot C C ≤ 2 ∧
    plane (1+edge C 0 2+(dot (diag3 x y z) C)^2) (4*edge C 0 2) ≤ l)

theorem selected_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) (k : ι) (hk : k ∈ s) (n : s.card = 4)
    {x y z : ℝ} (hu : x^2+y^2+z^2=1) (hs : x+y+z=0) (h1 : y ≤ x) (h2 : z ≤ y)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C)=0)
    (tr : ∑ i, f i = 6*(1+dot C C))
    (sq : ∑ i, f i^2 ≤ moment (jump (diag3 x y z) C))
    (pick : PhaseCase x y z C (f k)) : 0 ≤ ∑ i ∈ sᶜ, f i := by
  have pos : 0 ≤ 1+dot C C := by
    rw [offdiag_cost C hc]
    linarith only [edge_nonneg C 0 2,rest_nonneg C]
  apply four_roots f s k hk n pos tr sq (moment_cap hu C hc ht)
  rcases pick with ⟨o,v,test⟩|⟨ey,v,test⟩
  · exact principal_case hu hs h1 h2 C hc ht o v test
  subst y
  have ez : z = -x := by linarith
  subst z
  exact singular_case (by nlinarith only [hu]) C hc ht v test

end ThreeAudit
