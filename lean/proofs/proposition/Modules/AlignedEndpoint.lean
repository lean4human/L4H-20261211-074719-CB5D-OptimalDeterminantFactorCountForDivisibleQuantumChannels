import ReorderAxes
open Matrix Residual Finset
noncomputable section
namespace HighAudit
variable {d m : ℕ} {U V : Axes d m}

theorem recover (ur : U*Uᴴ=1) (vr : V*Vᴴ=1) (L : Square (Fin d)) :
    frame U V (Uᴴ*L*V) = L := by
  unfold frame
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ur,Matrix.one_mul,Matrix.mul_assoc,vr,Matrix.mul_one]

theorem aligned_endpoint {ι : Type} [Fintype ι] [DecidableEq ι]
    (hd : 4 ≤ d) (hm : d=2+m) (L : Square (Fin d)) (ht : trace L=0)
    (u : Uᴴ*U=1) (ur : U*Uᴴ=1) (v : Vᴴ*V=1) (vr : V*Vᴴ=1)
    (c : ∀ i j, U i (.inr j)=V i (.inr j)) (p : ℝ) (hp : 0 < p)
    (rc : RowCol (Uᴴ*L*V) p)
    (top : ∀ x : Fin d → ℂ, ∑ j, ‖(Lᴴ *ᵥ x) j‖^2 ≤ p*(∑ j, ‖x j‖^2))
    (f : ι → ℝ) (a : Finset ι) (k : ι) (hk : k ∈ a) (card : (a.card:ℝ)=2*d-2)
    (tr : ∑ j, f j = 2*(d:ℝ)*hs L) (sq : ∑ j, f j^2 = moments (2*d) L)
    (b : CB5D.PhysicalBounds d m L V (f k)) :
    0 ≤ ∑ j ∈ aᶜ, f j := by
  let A := Vᴴ*L*V
  let R := Uᴴ*L*V
  obtain ⟨s,T,Z,W,X,bt,htr,hb,ht0,hx,hu0,htu,hu,t,hmo,low⟩ := b
  let L₀ := V * base A s * Vᴴ
  let F := L-L₀
  have eq : L₀+F=L := by unfold F; abel
  have m₀ : Uᴴ*L₀*V=base R s := (mixed u v vr c L s).1
  have m₁ : Uᴴ*F*V=R-base R s := by
    unfold F
    rw [Matrix.mul_sub,Matrix.sub_mul,m₀]
  have he : trace (resid R s)=0 := by
    rw [tail_trace,show R.toBlocks₂₂=A.toBlocks₂₂ from (mixed u v vr c L s).2]
    exact comp_trace vr L ht s bt
  have hl : L₀ = frame (columns U) (columns V)
      (split (single p) (model (pivot m) (R (.inl 1) (.inl 1)) s)) := by
    rw [← perm_base R s p rc,unperm,← m₀,recover ur vr]
  have hf : F = frame (columns U) (columns V) (split (0 : Square Unit) (resid R s)) := by
    rw [← perm_resid R s p rc,unperm,← m₁,recover ur vr]
  have high : 2*(d:ℝ)=8 ∨ 10 ≤ 2*(d:ℝ) := by
    rcases hd.eq_or_lt with e|e
    · left; rw [← e];norm_num
    · right;exact_mod_cast (show 10 ≤ 2*d by omega)
  have dim : 2*(d:ℝ)=2*(m:ℝ)+4 := by rw [hm]; push_cast; ring
  exact frame_endpoint (columns_iso U u) (columns_iso V v) (single p) (resid R s)
    (pivot m) (R (.inl 1) (.inl 1)) s (tail_diag R s) he hl hf htr
    (by rw [eq,single_hs p hp.le];exact top) high dim hb ht0 hx hu0 htu hu t hmo f a k hk card
    (by rw [eq];exact tr) (by rw [eq];exact sq.le) low

end HighAudit
