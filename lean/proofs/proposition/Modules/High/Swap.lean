import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Residual
variable {n : Type} [Fintype n]
abbrev M (n : Type) := Matrix n n ℂ
abbrev Quad (n : Type) := n → n → n → n → ℂ
def hs (R : M n) := (trace (Rᴴ * R)).re
def tot (f : Quad n) := ∑ i, ∑ k, ∑ j, ∑ l, f i k j l
def wedge (v : Quad n) : Quad n :=
  fun i k j l => v i k j l - v k i j l - v i k l j + v k i l j

theorem flipRow (f : Quad n) :
    tot (fun i k j l => f k i j l) = tot f := by
  unfold tot
  rw [sum_comm]

theorem flipCol (f : Quad n) :
    tot (fun i k j l => f i k l j) = tot f := by
  unfold tot
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

theorem blocks (f : Quad n) :
    tot (fun i k j l => f j l i k) = tot f := by
  unfold tot
  have h : (∑ i : n × n, ∑ j : n × n, f j.1 j.2 i.1 i.2) =
      ∑ j : n × n, ∑ i : n × n, f j.1 j.2 i.1 i.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem square_swap (v : Quad n) :
    tot (fun i k j l => conj (wedge v i k j l) * wedge v i k j l) =
    4 * tot (fun i k j l => conj (v i k j l) * wedge v i k j l) := by
  let f : Quad n := fun i k j l => conj (v i k j l) * wedge v i k j l
  have both : tot (fun i k j l => f k i l j) = tot f :=
    (flipRow (fun i k j l => f i k l j)).trans (flipCol f)
  have rhs : (4:ℂ)*tot f = tot f + tot (fun i k j l => f k i j l) +
      tot (fun i k j l => f i k l j) + tot (fun i k j l => f k i l j) := by
    rw [both,flipRow f,flipCol f];ring
  rw [rhs]
  unfold tot
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [f,wedge,map_sub,map_add]
  ring

theorem wedge_nonneg (v : Quad n) :
    0 ≤ (tot (fun i k j l => conj (v i k j l) * wedge v i k j l)).re := by
  have eq := congrArg Complex.re (square_swap v)
  have np : 0 ≤ (tot (fun i k j l => conj (wedge v i k j l) * wedge v i k j l)).re := by
    simp only [tot,Complex.re_sum]
    refine sum_nonneg fun i _ => sum_nonneg fun k _ =>
      sum_nonneg fun j _ => sum_nonneg fun l _ => ?_
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  rw [eq] at np
  norm_num at np
  exact np

def tens (R E : M n) : Quad n := fun i k j l => R i j * E k l
def pair (R E : M n) := trace (Rᴴ*E)

theorem pair_entry (R E : M n) : pair R E = ∑ i, ∑ j, conj (R i j)* E i j := by
  simp only [pair,trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def]
  rw [sum_comm]

theorem tensor_pair (R E X Y : M n) :
    tot (fun i k j l => conj (tens R E i k j l)*tens X Y i k j l) = pair R X * pair E Y := by
  rw [pair_entry,pair_entry]
  unfold tot
  simp only [tens,map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem contractCol (R E : M n) :
    tot (fun i k j l => conj (tens R E i k j l)*tens R E i k l j) =
      pair (R*Eᴴ) (R*Eᴴ) := by
  rw [pair_entry]
  simp only [tot,tens,mul_apply,conjTranspose_apply,Complex.star_def,map_sum,map_mul,
    starRingEnd_self_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

theorem contractRow (R E : M n) :
    tot (fun i k j l => conj (tens R E i k j l)*tens R E k i j l) =
      pair (Rᴴ*E) (Rᴴ*E) := by
  rw [← blocks (fun i k j l => conj (tens R E i k j l)*tens R E k i j l),pair_entry]
  simp only [tot,tens,mul_apply,conjTranspose_apply,Complex.star_def,map_sum,map_mul,
    starRingEnd_self_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

end Residual
