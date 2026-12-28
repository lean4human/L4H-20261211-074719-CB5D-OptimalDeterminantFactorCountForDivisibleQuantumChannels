import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Matrix
open scoped ComplexConjugate
namespace ThreeAudit
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private theorem traceless_quartic (A : Mat) (ha : trace A = 0) :
    2*trace (A*A*(A*A)) = trace (A*A)^2 := by
  simp only [trace,diag_apply,Fin.sum_univ_three] at ha
  have ea : A 2 2 = -(A 0 0+A 1 1) := eq_neg_of_add_eq_zero_right ha
  simp only [trace,diag_apply,mul_apply,Fin.sum_univ_three,ea]
  ring

theorem mixed_quartic (A B : Mat) (ha : trace A = 0) (hb : trace B = 0) :
    2 * trace (A*B*(A*B)) + 4 * trace (A*A*(B*B)) =
      trace (A*A)*trace (B*B) + 2*trace (A*B)^2 := by
  let S := A*A+B*B
  let T := A*B+B*A
  have hs : (A+B)*(A+B) = S+T := by unfold S T; noncomm_ring
  have hd : (A-B)*(A-B) = S-T := by unfold S T; noncomm_ring
  have hp := traceless_quartic (A+B) (by rw [trace_add, ha, hb, add_zero])
  have hm := traceless_quartic (A-B) (by rw [trace_sub, ha, hb, sub_self])
  rw [hs] at hp
  rw [hd] at hm
  have he : 2*trace (S*S)+2*trace (T*T) = (trace S)^2+(trace T)^2 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      trace_add, trace_sub] at hp hm
    linear_combination (hp+hm)/2
  have h₁ : trace (B*A*(B*A)) = trace (A*B*(A*B)) := by
    rw [Matrix.mul_assoc, trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have h₂ : trace (A*B*(B*A)) = trace (A*A*(B*B)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have h₃ : trace (B*A*(A*B)) = trace (A*A*(B*B)) := (trace_mul_comm _ _).trans h₂
  simp only [S, T, Matrix.add_mul, Matrix.mul_add, trace_add,
    trace_mul_comm (B*B) (A*A), trace_mul_comm B A, h₁, h₂, h₃] at he
  linear_combination (he-traceless_quartic A ha-traceless_quartic B hb)/2

theorem comm_square (A B : Mat) :
    trace ((A*B-B*A)*(A*B-B*A)) =
      2*trace (A*B*(A*B))-2*trace (A*A*(B*B)) := by
  have e : trace (B*A*(B*A)) = trace (A*B*(A*B)) := by
    rw [Matrix.mul_assoc,trace_mul_comm B];simp only [Matrix.mul_assoc]
  have c : trace (A*B*(B*A)) = trace (A*A*(B*B)) := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ A]; simp only [Matrix.mul_assoc]
  have u : trace (B*A*(A*B)) = trace (A*A*(B*B)) := (trace_mul_comm _ _).trans c
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,e,c,u]
  ring

theorem identity (L : Mat) (h : trace L = 0) :
    6*trace (Lᴴ*L*(Lᴴ*L)) + 4*trace (Lᴴ*L)^2 +
      2*(Complex.normSq (trace (L*L)) : ℂ) =
    6*trace (Lᴴ*L)^2 + 3*(Complex.normSq (trace (L*L)) : ℂ) +
      2*trace ((Lᴴ*L-L*Lᴴ)*(Lᴴ*L-L*Lᴴ)) := by
  have ha : trace Lᴴ = 0 := by rw [trace_conjTranspose,h,star_zero]
  have m := mixed_quartic Lᴴ L ha h
  have e : trace (Lᴴ*Lᴴ) = conj (trace (L*L)) := by
    rw [← conjTranspose_mul,trace_conjTranspose];rfl
  rw [e,mul_comm (conj _),Complex.mul_conj] at m
  rw [comm_square]
  linear_combination m

end ThreeAudit
