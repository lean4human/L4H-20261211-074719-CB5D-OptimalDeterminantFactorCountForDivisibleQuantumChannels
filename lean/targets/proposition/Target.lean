import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    let Index := Fin d × Fin d
    let SmallMatrix := Matrix (Fin d) (Fin d) ℂ
    let ChannelMatrix := Matrix Index Index ℂ
    let matrixUnit : Index → SmallMatrix := fun ab i j =>
      if (i, j) = ab then 1 else 0
    let isGenerator : ChannelMatrix → Prop := fun G =>
      ∃ H : SmallMatrix, Matrix.conjTranspose H = H ∧
        ∃ m : ℕ, ∃ jumps : Fin m → SmallMatrix,
          ∀ u v : Index,
            let X := matrixUnit v
            G u v = Complex.I * (X * H - H * X) u.1 u.2 +
              (Finset.univ : Finset (Fin m)).sum (fun t =>
                let L := jumps t
                let Q := Matrix.conjTranspose L * L
                (L * X * Matrix.conjTranspose L) u.1 u.2 -
                  (Q * X + X * Q) u.1 u.2 / 2)
    let isGeneratorExponential : ChannelMatrix → Prop := fun E =>
      ∃ G : ChannelMatrix, isGenerator G ∧
        ∀ u v : Index,
          HasSum (fun n : ℕ => (G ^ n) u v / (Nat.factorial n : ℂ)) (E u v)
    let isDivisible : ChannelMatrix → Prop := fun T =>
      ∀ ε : ℝ, 0 < ε →
        ∃ factors : List ChannelMatrix,
          (∀ E ∈ factors, isGeneratorExponential E) ∧
            ∀ u v : Index, ‖(List.prod factors) u v - T u v‖ ≤ ε
    let isSortedSpectrum : ChannelMatrix → (Fin (d * d) → ℝ) → Prop :=
      fun T s =>
        (∀ i, 0 ≤ s i) ∧ Monotone s ∧
          ∃ indexEquiv : Fin (d * d) ≃ Index, ∃ U : ChannelMatrix,
            Matrix.conjTranspose U * U = 1 ∧
              Matrix.conjTranspose T * T =
                U * Matrix.diagonal (fun u => (s (indexEquiv.symm u) : ℂ) ^ 2) *
                  Matrix.conjTranspose U
    let isAdmissible : ℕ → Prop := fun k =>
      k < d * d ∧
        ∀ T : ChannelMatrix, isDivisible T →
          ∀ s : Fin (d * d) → ℝ, isSortedSpectrum T s →
            ∃ detT : ℝ, Matrix.det T = (detT : ℂ) ∧
              0 ≤ detT ∧
                detT ≤ ((Finset.univ : Finset (Fin (d * d))).filter
                  (fun i => i.val < k)).prod s
    IsGreatest {k : ℕ | isAdmissible k} (2 * d - 2)
