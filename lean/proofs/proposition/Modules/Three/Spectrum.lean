import Three.Coordinates
import Mathlib.Algebra.Order.Chebyshev
open Matrix Finset
noncomputable section
namespace ThreeAudit

theorem principal_case {x y z l : ℝ} (hu : x^2+y^2+z^2=1)
    (hs : x+y+z=0) (h1 : y ≤ x) (h2 : z ≤ y)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x y z) C) = 0)
    (ho : dot (diag3 x y z) C = 0) (hle : dot C C ≤ 1/2)
    (hl : plane ((x-z)^2/2+edge C 0 2) (2*(x-z)^2*edge C 0 2) ≤ l) :
    enough (1+dot C C) (moment (jump (diag3 x y z) C)) l := by
  obtain ⟨hr,eq⟩ := ordered_gaps hu hs h1 h2
  have hn := offdiag_cost C hc
  have m := jump_excess _ _ (diag_herm x y z) hc ht
  rw [diag_self,hu,ho] at m
  refine principal hr (edge_nonneg C 0 2) (rest_nonneg C) (by linarith) (by linarith) m ?_ hl
  rw [difference_cost,hn,rest]
  have p : 0 ≤ 6-2*(x-z)^2 := by linarith only [eq,sq_nonneg (x-y),sq_nonneg (y-z)]
  have q : 0 ≤ 6-2*(x-z)^2-2*(x-y)^2 := by linarith only [eq,sq_nonneg (y-z)]
  have r : 0 ≤ 6-2*(x-z)^2-2*(y-z)^2 := by linarith only [eq,sq_nonneg (x-y)]
  linarith only [mul_nonneg p (diag_nonneg C),
    mul_nonneg q (edge_nonneg C 0 1),mul_nonneg r (edge_nonneg C 1 2)]

theorem singular_case {x l : ℝ} (hx : x^2=1/2)
    (C : Mat) (hc : Cᴴ=C) (ht : trace (jump (diag3 x 0 (-x)) C)=0)
    (hle : dot C C ≤ 2)
    (hl : plane (1+edge C 0 2+(dot (diag3 x 0 (-x)) C)^2) (4*edge C 0 2) ≤ l) :
    enough (1+dot C C) (moment (jump (diag3 x 0 (-x)) C)) l := by
  have hn := offdiag_cost C hc
  have hu : x^2+(0:ℝ)^2+(-x)^2=1 := by nlinarith
  have hd := diagonal_projection hu C
  have m := jump_excess _ _ (diag_herm x 0 (-x)) hc ht
  rw [diag_self,hu] at m
  have hw : 0 ≤ rest C - (dot (diag3 x 0 (-x)) C)^2 := by
    unfold rest
    linarith only [hd,edge_nonneg C 0 1,edge_nonneg C 1 2]
  refine singular (le_add_of_nonneg_right (sq_nonneg _)) (edge_nonneg C 0 2)
    (by linarith [rest_nonneg C]) hw (by linarith) m ?_ hl
  rw [difference_cost,hn,rest,show (x- -x)^2=2 by nlinarith,
      show (x-0)^2=1/2 by nlinarith,show (0- -x)^2=1/2 by nlinarith]
  linarith only [hd]

theorem four_roots {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (s : Finset ι) (k : ι) (hk : k ∈ s) (n : s.card = 4)
    {N M : ℝ} (hN : 0 ≤ N) (tr : ∑ i, f i = 6*N) (sq : ∑ i, f i^2 ≤ M)
    (mBound : M ≤ 12*N^2) (cut : enough N M (f k)) : 0 ≤ ∑ i ∈ sᶜ, f i := by
  have sub : ∑ i ∈ s, f i^2 ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)).trans sq
  have ub : ∑ i ∈ s, f i ≤ 6*N := by
    rcases cut with h|⟨_,h⟩
    · have a := sq_sum_le_card_mul_sum_sq (s:=s) (f:=f)
      rw [n] at a
      norm_num at a
      exact le_of_sq_le_sq (by linarith only [a,sub,h]) (by positivity)
    have up : f k ≤ 6*N := by
      have a := (Finset.single_le_sum (f:=fun i => f i ^2) (fun i _ => sq_nonneg _) hk).trans sub
      exact le_of_sq_le_sq (by linarith only [a,mBound,sq_nonneg N]) (by positivity)
    have er : (s.erase k).card = 3 := by rw [card_erase_of_mem hk,n]
    rw [← sum_erase_add _ _ hk] at sub ⊢
    have a := sq_sum_le_card_mul_sum_sq (s:=s.erase k) (f:=f)
    rw [er] at a
    norm_num at a
    exact le_sub_iff_add_le.mp (le_of_sq_le_sq (by linarith only [a,sub,h]) (sub_nonneg.mpr up))
  linarith only [Finset.sum_add_sum_compl s f,tr,ub]

end ThreeAudit
