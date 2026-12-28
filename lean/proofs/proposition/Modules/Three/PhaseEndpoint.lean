import Three.SpectrumBridge
open Matrix MomentAudit Finset
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace ThreeAudit

def PlaneEstimate : Prop :=
  ∀ (x y z : ℝ) (C : Mat), Cᴴ=C → ∀ l : ℝ,
    ((l:ℂ) • (1:Channel) - negTwice (jump (diag3 x y z) C)).PosSemidef →
    plane ((x-z)^2/2+((C 0 0).re-(C 2 2).re)^2/2+edge C 0 2)
      (2*(x-z)^2*edge C 0 2) ≤ l

theorem apply_plane (p : PlaneEstimate) {x y z l : ℝ} {C : Mat}
    (hc : Cᴴ=C) (hs : x+y+z=0) (hu : x^2+y^2+z^2=1) (r : Branch x y z C)
    (b : ((l:ℂ) • (1:Channel) - negTwice (jump (diag3 x y z) C)).PosSemidef) :
    PhaseCase x y z C l := by
  have pl := p x y z C hc l b
  rcases r with ⟨o,v⟩|⟨ey,v⟩
  · refine .inl ⟨o,v,le_trans (compression_monotone ?_ ?_) pl⟩
    · exact add_nonneg (by positivity) (edge_nonneg ..)
    · linarith only [sq_nonneg ((C 0 0).re-(C 2 2).re)]
  refine .inr ⟨ey,v,?_⟩
  have ez : z = -x := by linarith
  have h : x^2=1/2 := by rw [ey,ez] at hu; linarith only [hu]
  have a : (x-z)^2 = 2 := by rw [ez]; linarith only [h]
  have t : dot (diag3 x y z) C ^ 2 = ((C 0 0).re-(C 2 2).re)^2/2 := by
    rw [diag_dot,ey,ez]
    linear_combination ((C 0 0).re-(C 2 2).re)^2 * h
  rw [t,add_right_comm]
  rw [a] at pl
  norm_num at pl
  exact pl

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem with_maximum (p : PlaneEstimate) (L : Mat) (ht : trace L=0) (hn : L≠0)
    (V : Columns ι) (f : ι → ℝ) (hv : V*Vᴴ=1) (hv' : Vᴴ*V=1)
    (d : negTwice L = V * specDiag f * Vᴴ)
    (k : ι) (hk : ∀ i, f i ≤ f k) (s : Finset ι) (m : k ∈ s) (n : s.card=4) :
    0 ≤ ∑ i ∈ sᶜ, f i := by
  obtain ⟨w,U,x,y,z,C,hw,u,v,hc,_,hs,hu,a,b,j,r⟩ := choose_phase L ht hn
  have l := transport_bound L U u v (f k) w (spectral_bound L V f hv d k hk)
  obtain ⟨Y,hY,q⟩ := scaled_spectrum L U u v w V f hv' d
  rw [← j] at l q
  have tr : trace (jump (diag3 x y z) C)=0 := by
    rw [j,basis_trace u,trace_smul,ht,smul_zero]
  obtain ⟨t,e⟩ := actual_moments hu C hc tr Y _ hY q
  have pos := selected_spectrum (fun i => Complex.normSq w * f i) s k m n hu hs a b C hc tr t e.le
    (apply_plane p hc hs hu r l)
  rw [← Finset.mul_sum] at pos
  exact nonneg_of_mul_nonneg_right pos (Complex.normSq_pos.mpr hw)

theorem any_four (f : ι → ℝ) (k : ι) (hk : ∀ i, f i ≤ f k)
    (test : ∀ s : Finset ι, k ∈ s → s.card=4 → 0 ≤ ∑ i ∈ sᶜ, f i)
    (s : Finset ι) (n : s.card=4) : 0 ≤ ∑ i ∈ sᶜ, f i := by
  by_cases h : k ∈ s
  · exact test s h n
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by rw [n]; decide)
  have nk : k ∉ s.erase i := by simp [h]
  let r := insert k (s.erase i)
  have t := test r (mem_insert_self ..) (by
    rw [show r=insert k (s.erase i) from rfl,card_insert_of_notMem nk,card_erase_of_mem hi,n])
  have sm : ∑ j ∈ s, f j ≤ ∑ j ∈ r, f j := by
    rw [show r=insert k (s.erase i) from rfl,sum_insert nk,← add_sum_erase _ f hi]
    exact add_le_add_left (hk i) _
  linarith only [sm,t,Finset.sum_add_sum_compl s f,Finset.sum_add_sum_compl r f]

end ThreeAudit
