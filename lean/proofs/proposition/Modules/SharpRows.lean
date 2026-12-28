import SharpJump

open NormedSpace Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace CB5D
namespace Sharp

variable {d : ℕ} (a b : Fin d)

lemma decay_power (hab : a ≠ b) (y : Index d) (n : ℕ) :
    (jump a b ^ n) (b,b) y = (-1:ℂ)^n * (1 : Channel d) (b,b) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [row_decay a b hab,neg_mul,Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply, Matrix.one_mul, ih, pow_succ']
    ring

lemma stable_power (hab : a ≠ b) (x y : Index d) (hx : stable b x) (n : ℕ) :
    (jump a b ^ n) x y =
      (if n = 0 then (1 : Channel d) x y +
        (1 : Channel d) x (a,a) * (1 : Channel d) (b,b) y else 0) -
      (1 : Channel d) x (a,a) * (1 : Channel d) (b,b) y * (-1:ℂ)^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [row_stable a b x _ hx,ite_mul,zero_mul,← ite_sum_zero,← Matrix.mul_apply,
      Matrix.one_mul,decay_power a b hab, Nat.succ_ne_zero,ite_false,zero_sub]
    by_cases h : x=(a,a) <;> simp [h, Matrix.one_apply,pow_succ]

def gain : ℝ := 1 - Real.exp (-1)
lemma gain_pos : 0 < gain := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

theorem stable_row (hab : a ≠ b) (x y : Index d) (hx : stable b x) :
    exp (jump a b) x y = (1 : Channel d) x y +
      (1 : Channel d) x (a,a) * (1 : Channel d) (b,b) y * (gain : ℂ) := by
  let w := (1 : Channel d) x (a,a) * (1 : Channel d) (b,b) y
  have h : HasSum (fun n : ℕ => (-1:ℂ)^n / (n.factorial:ℂ)) (Real.exp (-1) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one, Complex.exp_eq_exp_ℂ]
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-1:ℂ)
  have s := (hasSum_ite_eq (0:ℕ) ((1 : Channel d) x y + w)).sub (h.mul_left w)
  have su : HasSum (fun n : ℕ => (jump a b ^ n) x y / (n.factorial:ℂ))
      ((1 : Channel d) x y + w - w * (Real.exp (-1) : ℂ)) := by
    refine s.congr_fun fun n => ?_
    rw [stable_power a b hab x y hx n]
    change ((if n=0 then (1 : Channel d) x y + w else 0) - w * (-1:ℂ)^n) / _ = _
    rw [sub_div,mul_div_assoc]
    by_cases hn : n=0 <;> simp [hn]
  rw [(hasSum_exp_entry (jump a b) x y).unique su, gain, Complex.ofReal_sub, Complex.ofReal_one]
  dsimp only [w]
  ring

lemma stable_ne {x : Index d} (hx : stable b x) : x ≠ (b,b) :=
  fun h => hx.1 (congrArg Prod.fst h)

lemma gram (hab : a ≠ b) (x y : Index d) (hx : stable b x) (hy : stable b y) :
    (exp (jump a b) * (exp (jump a b))ᴴ) x y =
      if x=y then (if x=(a,a) then (↑(1+gain^2:ℝ) : ℂ) else 1) else 0 := by
  have xne := stable_ne b hx
  have yne := stable_ne b hy
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,stable_row a b hab x _ hx,stable_row a b hab y _ hy,
    Matrix.one_apply,star_add,star_mul,apply_ite star,star_one,star_zero,
    Complex.star_def,Complex.conj_ofReal,add_mul,mul_add,Finset.sum_add_distrib]
  simp [mul_ite,ite_mul,xne,Ne.symm yne]
  by_cases he : x=y
  · subst y
    by_cases h : x=(a,a) <;> simp [h]
    ring
  · by_cases h : x=(a,a)
    · subst x
      simp [he,Ne.symm he]
    · simp [he,h]

end Sharp
end CB5D
end
