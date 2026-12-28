import High.FrameEndpoint
import Generator
open Matrix
open scoped ComplexOrder
noncomputable section
namespace CB5D
open MomentAudit (negTwice)

def PhysicalBounds (d m : ℕ) (L : SmallMatrix d)
    (V : Matrix (Fin d) (Fin 2 ⊕ Fin m) ℂ) (l : ℝ) : Prop :=
  let B := (Vᴴ * L * V).toBlocks₁₁
  ∃ (s : ℂ) (T Z U X : ℝ),
    let L₀ := V * Matrix.fromBlocks B 0 0 (s • (1 : SmallMatrix m)) * Vᴴ
    B.trace + (m:ℂ)*s = 0 ∧
    (L₀*(L-L₀)).trace = 0 ∧
    ((m:ℝ)+2)*Residual.hs L₀ = ((m:ℝ)+2)*T + m*X ∧
    0 ≤ T ∧ 0 ≤ X ∧ 0 ≤ U ∧ Z+U ≤ T ∧ U^2+2*T*U=T^2-Z^2 ∧
    ‖(L₀*L₀).trace‖ ≤ Z+Residual.hs L₀-T ∧
    Residual.moments (2*(d:ℝ)) L₀-(2*T+U)^2 ≤
      2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2 ∧
    2*T+U ≤ l

def PhysicalInput (d m : ℕ) : Prop :=
  ∀ (L : SmallMatrix d), L.trace=0 → L≠0 →
  ∀ (V : Matrix (Fin d) (Fin 2 ⊕ Fin m) ℂ), Vᴴ*V=1 → V*Vᴴ=1 →
  ∀ l : ℝ, ((l:ℂ) • (1 : Channel d) - negTwice L).PosSemidef →
    PhysicalBounds d m L V l
end CB5D
