import High.Envelope
open Matrix Finset General4
noncomputable section
namespace Residual

theorem upper_purity {N P S : ℝ} (hN : 0 ≤ N)
    (hp : P ≤ 703/1000*N) (hs : S ≤ P*N) (hs' : S ≤ P^2+(N-P)^2) :
    S ≤ 7/12*N^2 := by
  rcases le_total P (N/2) with a|a
  · linarith only [hs,mul_le_mul_of_nonneg_right a hN,sq_nonneg N]
  have t : 0 ≤ 703/1000*N+P-N := by linarith
  linarith only [hs',mul_nonneg (sub_nonneg.mpr hp) t,sq_nonneg N]

theorem outer {h N P S M : ℝ} (hh : 8 ≤ h) (hN : 0 ≤ N)
    (hp : P ≤ 703/1000*N) (hs : S ≤ P*N) (hs' : S ≤ P^2+(N-P)^2)
    (hm : M ≤ h*S+6*N^2) : (h-2)*M ≤ (h*N)^2 := by
  have L := upper_purity hN hp hs hs'
  have r : M ≤ (7/12*h+6)*N^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_left L (by linarith : 0 ≤ h)]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ h-2 by linarith),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5*h-18 by linarith)) (sq_nonneg N)]

theorem moment_upper {n : Type} [Fintype n] (L : M n) (h : ℝ) :
    moments h L ≤ h*energy L+6*(Residual.hs L)^2 := by
  unfold moments
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (square_trace L) 2]

theorem combined {n : Type} [Fintype n] (L : M n) {h P l : ℝ}
    (hdim : h=8 ∨ 10 ≤ h)
    (hs : energy L ≤ P*Residual.hs L) (hs' : energy L ≤ P^2+(Residual.hs L-P)^2)
    (lower : closeRange h (Residual.hs L) (Residual.hs L-P) → 0 ≤ budget h (Residual.hs L) l (moments h L)) :
    (h-2)*moments h L ≤ (h*Residual.hs L)^2 ∨
      (h-3)*(moments h L-l^2) ≤ (h*Residual.hs L-l)^2 := by
  have high : 8 ≤ h := by rcases hdim with e|e <;> linarith
  rcases le_total P (703/1000*Residual.hs L) with a|a
  · exact .inl (outer high (hs_pos L) a hs hs' (moment_upper L h))
  have close : closeRange h (Residual.hs L) (Residual.hs L-P) := by
    rcases hdim with e|e
    · exact .inl ⟨e,by linarith⟩
    exact .inr ⟨e,by linarith [hs_pos L]⟩
  have b := lower close
  unfold budget quadratic at b
  exact .inr (by linarith only [b])

theorem spectrum {n ι : Type} [Fintype n] [Fintype ι] [DecidableEq ι]
    (L : M n) (f : ι → ℝ) (s : Finset ι) (k : ι) (hk : k ∈ s)
    {h P : ℝ} (hdim : h=8 ∨ 10 ≤ h) (card : (s.card:ℝ)=h-2)
    (ht : ∑ i, f i = h*Residual.hs L) (hm : ∑ i, f i^2 ≤ moments h L)
    (hp : P ≤ Residual.hs L) (hs : energy L ≤ P*Residual.hs L) (hs' : energy L ≤ P^2+(Residual.hs L-P)^2)
    (lower : closeRange h (Residual.hs L) (Residual.hs L-P) → 0 ≤ budget h (Residual.hs L) (f k) (moments h L)) :
    0 ≤ ∑ i ∈ sᶜ, f i := by
  have high : 8 ≤ h := by rcases hdim with e|e <;> linarith
  have hh : 0 ≤ h := by linarith
  have pos := hs_pos L
  have sub : ∑ i ∈ s, f i^2 ≤ moments h L :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)).trans hm
  have ub : ∑ i ∈ s, f i ≤ h*Residual.hs L := by
    rcases combined L hdim hs hs' lower with a|a
    · have t := sq_sum_le_card_mul_sum_sq (s:=s) (f:=f)
      rw [card] at t
      exact le_of_sq_le_sq (t.trans ((mul_le_mul_of_nonneg_left sub
        (show 0 ≤ h-2 by linarith)).trans a)) (mul_nonneg hh pos)
    have big : f k ≤ h*Residual.hs L := by
      have ksq := (single_le_sum (f:=fun i => f i^2) (fun i _ => sq_nonneg _) hk).trans sub
      have hS := hs.trans (mul_le_mul_of_nonneg_right hp pos)
      have e : (h+6) ≤ h^2 := by nlinarith only [high,sq_nonneg (h-8)]
      apply le_of_sq_le_sq _ (mul_nonneg hh pos)
      linarith only [ksq,moment_upper L h,mul_le_mul_of_nonneg_left hS hh,
        mul_le_mul_of_nonneg_right e (sq_nonneg (Residual.hs L))]
    have er : ((s.erase k).card:ℝ)=h-3 := by
      rw [card_erase_of_mem hk,Nat.cast_sub (card_pos.mpr ⟨k,hk⟩),Nat.cast_one,card];ring
    rw [← sum_erase_add _ _ hk] at sub ⊢
    have t := sq_sum_le_card_mul_sum_sq (s:=s.erase k) (f:=f)
    rw [er] at t
    have r := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr sub) (by linarith : 0 ≤ h-3)
    exact le_sub_iff_add_le.mp (le_of_sq_le_sq (t.trans (r.trans a)) (sub_nonneg.mpr big))
  linarith only [Finset.sum_add_sum_compl s f,ht,ub]

end Residual
