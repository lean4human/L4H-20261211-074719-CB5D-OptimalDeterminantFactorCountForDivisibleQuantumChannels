import Compression
import Plane

open scoped Matrix ComplexOrder ComplexConjugate

namespace CB5D

open MomentAudit (negTwice)

private noncomputable def planeMatrix (r s : ℝ) (u : ℂ) : SmallMatrix 2 :=
  let v := ((r : ℂ)+Complex.I*(s : ℂ))/2
  !![v, Complex.I*u; Complex.I*conj u, -v]

private theorem plane_trace (r s : ℝ) (u : ℂ) : (planeMatrix r s u).trace = 0 := by
  simp [planeMatrix, Matrix.trace_fin_two]

private theorem plane_gram_trace (r s : ℝ) (u : ℂ) :
    ((planeMatrix r s u)ᴴ * planeMatrix r s u).trace =
      ((r^2/2+s^2/2+2*Complex.normSq u : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [planeMatrix, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, pow_two] <;> ring

private theorem plane_commutator (r s : ℝ) (u : ℂ) :
    (planeMatrix r s u)ᴴ * planeMatrix r s u - planeMatrix r s u * (planeMatrix r s u)ᴴ =
      !![0, 2*Complex.I*(r : ℂ)*u; -2*Complex.I*(r : ℂ)*conj u, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [planeMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_ofNat] <;> ring

private theorem offdiag_square (r : ℝ) (u : ℂ) :
    let D : SmallMatrix 2 := !![0, 2*Complex.I*(r : ℂ)*u; -2*Complex.I*(r : ℂ)*conj u, 0]
    D*D = ((4*r^2*Complex.normSq u : ℝ) : ℂ) • 1 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private def extremePlane : Fin 2 ↪ Fin 3 where
  toFun := ![0, 2]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] private theorem extremePlane_zero : extremePlane 0 = 0 := rfl

@[simp] private theorem extremePlane_one : extremePlane 1 = 2 := rfl

theorem three_plane_bound (x y z : ℝ) (C : SmallMatrix 3) (hC : Cᴴ = C) (l : ℝ)
    (hl : ((l : ℂ) • (1 : Channel 3) - negTwice
      (Matrix.diagonal ![(x : ℂ), (y : ℂ), (z : ℂ)] + Complex.I • C)).PosSemidef) :
    let r := x-z
    let s := (C 0 0).re-(C 2 2).re
    let v := 2*Complex.normSq (C 0 2)
    let T := r^2/2+s^2/2+v
    T + Real.sqrt (T^2+2*r^2*v) ≤ l := by
  dsimp only
  let r := x-z
  let s := (C 0 0).re-(C 2 2).re
  let u := C 0 2
  let L : SmallMatrix 3 := Matrix.diagonal ![(x : ℂ), (y : ℂ), (z : ℂ)] + Complex.I • C
  let B := L.submatrix extremePlane extremePlane
  have h00 : ((C 0 0).re : ℂ) = C 0 0 := (RCLike.conj_eq_iff_re (K := ℂ)).mp <|
    congrArg (fun A : SmallMatrix 3 => A 0 0) hC
  have h22 : ((C 2 2).re : ℂ) = C 2 2 := (RCLike.conj_eq_iff_re (K := ℂ)).mp <|
    congrArg (fun A : SmallMatrix 3 => A 2 2) hC
  have h20 : conj u = C 2 0 := congrArg (fun A : SmallMatrix 3 => A 2 0) hC
  change conj (C 0 2) = C 2 0 at h20
  have hb : B - (B.trace/2) • 1 = planeMatrix r s u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, L, Matrix.trace_fin_two, Matrix.smul_apply, planeMatrix, r, s, u,
        h00, h22, h20, Complex.ofReal_sub] <;> try ring
  have hcomp := compression_scalar_bound extremePlane L l hl
  change ((l : ℂ) • (1 : Channel 2) - negTwice B).PosSemidef at hcomp
  rw [← negTwice_scalar_shift B (B.trace/2), hb] at hcomp
  have δeq : 2*r^2*(2*Complex.normSq u) = 4*r^2*Complex.normSq u := by ring
  change r^2/2+s^2/2+2*Complex.normSq u + Real.sqrt
    ((r^2/2+s^2/2+2*Complex.normSq u)^2+2*r^2*(2*Complex.normSq u)) ≤ l
  rw [δeq]
  apply plane_scalar_bound (planeMatrix r s u) (plane_trace r s u) (plane_gram_trace r s u)
    (mul_nonneg (by positivity) (Complex.normSq_nonneg _)) _ hcomp
  rw [plane_commutator]
  exact offdiag_square r u

end CB5D
