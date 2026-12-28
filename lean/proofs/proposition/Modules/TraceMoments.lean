import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Matrix
open scoped Kronecker ComplexConjugate
noncomputable section
namespace MomentAudit

abbrev M (n : Type) := Matrix n n ℂ
variable {n : Type}
def lr (A B : M n) : M (n × n) := A ⊗ₖ Bᵀ

lemma lr_entry (A B : M n) (i j k l : n) :
    lr A B (i,j) (k,l) = A i k * B l j := rfl

variable [Fintype n]
lemma trace_lr (A B : M n) :
    trace (lr A B) = trace A * trace B := by
  rw [lr,trace_kronecker,trace_transpose]

lemma trace_prod (A B C D : M n) :
    trace (lr A B * lr C D) = trace (A*C) * trace (D*B) := by
  rw [lr,lr,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,
    Matrix.trace_kronecker,trace_transpose]

variable [DecidableEq n]
def negTwice (L : M n) :=
  lr (Lᴴ*L) 1 + lr 1 (Lᴴ*L) - lr L Lᴴ - lr Lᴴ L

theorem first (L : M n) (hz : trace L = 0) :
    trace (negTwice L) = 2*(Fintype.card n:ℂ)*trace (Lᴴ*L) := by
  simp only [negTwice,trace_sub,trace_add,trace_lr,trace_one,trace_conjTranspose,hz,star_zero]
  ring

theorem second (L : M n) (hz : trace L = 0) :
    trace (negTwice L * negTwice L) =
    2*(Fintype.card n:ℂ)*trace ((Lᴴ*L)*(Lᴴ*L)) +
    4*trace (Lᴴ*L)^2 + 2*(Complex.normSq (trace (L*L)):ℂ) := by
  have e : trace (Lᴴ*Lᴴ) = conj (trace (L*L)) := by
    rw [← conjTranspose_mul,trace_conjTranspose];rfl
  have u : trace (L*Lᴴ) = trace (Lᴴ*L) := trace_mul_comm _ _
  have v : trace Lᴴ = 0 := by rw [trace_conjTranspose,hz,star_zero]
  simp only [negTwice,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    trace_sub,trace_add,trace_prod,Matrix.one_mul,Matrix.mul_one,trace_one,u,e,v,hz]
  rw [← Complex.mul_conj]
  ring

end MomentAudit
