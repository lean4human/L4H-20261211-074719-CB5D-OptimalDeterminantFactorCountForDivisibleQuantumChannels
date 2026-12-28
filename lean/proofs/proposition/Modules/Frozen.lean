import Target

open scoped Matrix

namespace CB5D

abbrev Index (d : ℕ) := Fin d × Fin d
abbrev SmallMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Channel (d : ℕ) := Matrix (Index d) (Index d) ℂ

def matrixUnit {d : ℕ} (v : Index d) : SmallMatrix d :=
  fun i j => if (i, j) = v then 1 else 0

def IsGenerator {d : ℕ} (G : Channel d) : Prop :=
  ∃ H : SmallMatrix d, Hᴴ = H ∧ ∃ m : ℕ, ∃ jumps : Fin m → SmallMatrix d,
    ∀ u v : Index d,
      let X := matrixUnit v
      G u v = Complex.I * (X * H - H * X) u.1 u.2 +
        ∑ t, let L := jumps t
             let Q := Lᴴ * L
             (L * X * Lᴴ) u.1 u.2 - (Q * X + X * Q) u.1 u.2 / 2

def IsGeneratorExponential {d : ℕ} (E : Channel d) : Prop :=
  ∃ G : Channel d, IsGenerator G ∧ ∀ u v : Index d,
    HasSum (fun n : ℕ => (G ^ n) u v / (Nat.factorial n : ℂ)) (E u v)

def IsDivisible {d : ℕ} (T : Channel d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ factors : List (Channel d),
    (∀ E ∈ factors, IsGeneratorExponential E) ∧
    ∀ u v : Index d, ‖factors.prod u v - T u v‖ ≤ ε

def IsSortedSpectrum {d : ℕ} (T : Channel d) (s : Fin (d * d) → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧ Monotone s ∧
  ∃ indexEquiv : Fin (d * d) ≃ Index d, ∃ U : Channel d,
    Uᴴ * U = 1 ∧ Tᴴ * T =
      U * Matrix.diagonal (fun u => (s (indexEquiv.symm u) : ℂ) ^ 2) * Uᴴ

def IsAdmissible (d k : ℕ) : Prop :=
  k < d * d ∧ ∀ T : Channel d, IsDivisible T →
    ∀ s : Fin (d * d) → ℝ, IsSortedSpectrum T s →
    ∃ detT : ℝ, T.det = (detT : ℂ) ∧ 0 ≤ detT ∧
      detT ≤ (Finset.univ.filter (fun i : Fin (d * d) => i.val < k)).prod s

theorem frozen_target : wishpool_target_prop ↔
    ∀ d : ℕ, 0 < d → IsGreatest {k | IsAdmissible d k} (2 * d - 2) := Iff.rfl

end CB5D
