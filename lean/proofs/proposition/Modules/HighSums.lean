import AlignedEndpoint
import AlignedFrame
open Matrix Residual Finset CB5D
open MomentAudit (negTwice)
open scoped ComplexOrder
noncomputable section
namespace HighAudit
variable {d m : ℕ}
theorem actual_moments (L : SmallMatrix d) (h : trace L=0)
    (V : Channel d) (f : Index d → ℝ) (v : Vᴴ*V=1)
    (e : negTwice L=V * diagonal (fun i => (f i : ℂ)) * Vᴴ) :
    ∑ i, f i = 2*(d:ℝ)*hs L ∧ ∑ i, f i^2 = moments (2*d) L := by
  obtain ⟨t,q⟩ := spectral_trace_moments v e
  have p : trace (Lᴴ*L) = (hs L:ℂ) := pair_diag L
  rw [MomentAudit.first _ h,Fintype.card_fin,p] at t
  rw [MomentAudit.second _ h,Fintype.card_fin,p] at q
  constructor
  · exact_mod_cast t.symm
  have r := congrArg Complex.re q.symm
  norm_num [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow,Complex.normSq_eq_norm_sq] at r
  exact r

theorem scalar_bound (L : SmallMatrix d) (V : Channel d) (f : Index d → ℝ)
    (v : V*Vᴴ=1) (e : negTwice L=V * diagonal (fun i => (f i : ℂ)) * Vᴴ)
    (k : Index d) (hk : ∀ i, f i ≤ f k) :
    ((f k:ℂ) • (1 : Channel d) - negTwice L).PosSemidef := by
  let D := diagonal (fun i => ((f k - f i:ℝ):ℂ))
  have hd : D.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast sub_nonneg.mpr (hk i)
  have he : D = (f k : ℂ) • (1 : Channel d) - diagonal (fun i => (f i:ℂ)) := by
    ext i j
    by_cases a : i=j <;> simp [D,a]
  have a := hd.mul_mul_conjTranspose_same V
  rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,v,← e] at a
  exact a

theorem replace_max {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (k : ι) (hk : ∀ i, f i ≤ f k) (n : ℕ) (hn : 0<n)
    (test : ∀ s : Finset ι, k ∈ s → s.card=n → 0 ≤ ∑ i ∈ sᶜ, f i)
    (s : Finset ι) (a : s.card=n) : 0 ≤ ∑ i ∈ sᶜ, f i := by
  by_cases h : k ∈ s
  · exact test s h a
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by rw [a]; exact hn)
  have nk : k ∉ s.erase i := by simp [h]
  let r := insert k (s.erase i)
  have t := test r (mem_insert_self ..) (by
    rw [show r=insert k (s.erase i) from rfl,card_insert_of_notMem nk,card_erase_of_mem hi,a];omega)
  have sm : ∑ j ∈ s, f j ≤ ∑ j ∈ r, f j := by
    rw [show r=insert k (s.erase i) from rfl,sum_insert nk,← add_sum_erase _ f hi]
    exact add_le_add_left (hk i) _
  linarith only [sm,t,Finset.sum_add_sum_compl s f,Finset.sum_add_sum_compl r f]

theorem high_sums (hd : 4 ≤ d) (hm : d=2+m) (ph : PhysicalInput d m)
    (L : SmallMatrix d) (ht : trace L=0) (hn : L≠0)
    (Y : Channel d) (f : Index d → ℝ) (y : Yᴴ*Y=1) (yr : Y*Yᴴ=1)
    (e : negTwice L = Y * diagonal (fun i => (f i:ℂ)) * Yᴴ)
    (s : Finset (Index d)) (c : s.card=d*d-(2*d-2)) : 0 ≤ ∑ i ∈ s, f i := by
  obtain ⟨p,hp,U,V,u,ur,v,vr,common,sv,top⟩ := exists_aligned_singular_frame hm L hn
  obtain ⟨k,_,a⟩ := exists_max_image univ f (by
    have : NeZero d := ⟨by omega⟩
    exact univ_nonempty)
  have hk : ∀ i, f i ≤ f k := fun i => a i (mem_univ _)
  have b := ph L ht hn V v vr (f k) (scalar_bound L Y f yr e k hk)
  obtain ⟨tr,sq⟩ := actual_moments L ht Y f y e
  have hit (r : Finset (Index d)) (i : k ∈ r) (n : r.card=2*d-2) : 0 ≤ ∑ j ∈ rᶜ, f j := by
    apply aligned_endpoint hd hm L ht u ur v vr common p hp (rows _ p sv) top f r k i _ tr sq b
    rw [n,Nat.cast_sub (by omega : 2≤2*d)]
    push_cast
    rfl
  have cs : sᶜ.card=2*d-2 := by
    rw [card_compl,c,Fintype.card_prod,Fintype.card_fin]
    have hh := Nat.mul_le_mul_right d (by omega : 2 ≤ d)
    omega
  have h := replace_max f k hk (2*d-2) (by omega) hit _ cs
  rwa [compl_compl] at h

end HighAudit
