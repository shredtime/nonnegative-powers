import GateLean.Defs

/-!
The shifted integer labels and their contribution at twice the exponent.
One ordered word is enough for both the replacement and the generator bounds.
-/
namespace GateLean
open Polynomial

theorem A_coeff (S : ℕ → Prop) (F i : ℕ) :
    (A S F).coeff i = if i < d F then wt S F i else 0 := by
  simp [A]

theorem wt_pos (S : ℕ → Prop) (F i : ℕ) : 0 < wt S F i := by
  unfold wt e
  split_ifs <;> positivity

theorem wt_upper (S : ℕ → Prop) (F i : ℕ) : wt S F i ≤ 4 * e F := by
  have h : 1 ≤ e F := by unfold e; exact one_le_pow₀ (by decide)
  unfold wt
  split
  · exact le_rfl
  · split
    · rename_i hn hh
      have hi : 1 < i := (hh.resolve_left hn).1
      have hk : 20*F+4-2*(i-1) ≤ 20*F+2 := by omega
      exact (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hk).trans_eq
        (show (2:ℤ)^(20*F+2) = 4 * e F by rw [pow_add]; unfold e; ring)
    · omega

theorem A_nn (S : ℕ → Prop) (F : ℕ) : CoeffNN (A S F) := by
  intro i
  rw [A_coeff]
  split
  · exact (wt_pos S F i).le
  · exact le_rfl

/-- Extract a single convolution summand from nonnegative polynomials. -/
theorem w_pair {p q : ℤ[X]} (hp : CoeffNN p) (hq : CoeffNN q) (i j : ℕ) :
    p.coeff i * q.coeff j ≤ (p*q).coeff (i+j) := by
  rw [coeff_mul]
  have hm : (i,j) ∈ Finset.antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum
    (f := fun v : ℕ × ℕ => p.coeff v.1 * q.coeff v.2)
    (fun v _ => mul_nonneg (hp v.1) (hq v.2)) hm

theorem w_pow_nn {p : ℤ[X]} (hp : CoeffNN p) (n : ℕ) : CoeffNN (p^n) := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero, coeff_one]
    split <;> decide
  | succ n ih =>
    rw [pow_succ]
    exact coeffNN_mul ih hp

theorem w_pow {p : ℤ[X]} (hp : CoeffNN p) (i n : ℕ) :
    p.coeff i ^ n ≤ (p ^ n).coeff (i*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (hp i)).trans (w_pair (w_pow_nn hp n) hp (i*n) i)

theorem w_word (S : ℕ → Prop) (F j : ℕ) (hf : 0 < F) (hj : 0 < j)
    (hb : j ≤ 2*F+1) :
    wt S F (1+j) * (4 * e F)^(j-1) ≤ (A S F ^ j).coeff (2*j) := by
  have hp := A_nn S F
  have h1 : (A S F).coeff 1 = 4 * e F := by
    rw [A_coeff, ite_eq_left (show 1 < d F by unfold d; omega)]
    simp [wt]
  have h2 : (A S F).coeff (1+j) = wt S F (1+j) := by
    rw [A_coeff, ite_eq_left (show 1+j < d F by unfold d; omega)]
  rw [← h1, ← h2]
  apply (mul_le_mul_of_nonneg_left (w_pow hp 1 (j-1)) (hp (1+j))).trans
  have h := w_pair hp (w_pow_nn hp (j-1)) (1+j) (1*(j-1))
  rwa [show 1+j+1*(j-1)=2*j by omega, ← pow_succ', Nat.sub_add_cancel hj] at h

theorem A_word (S : ℕ → Prop) (F j : ℕ) (hf : 0 < F) (hj : 0 < j)
    (hb : j ≤ 2*F+1) :
    (4 * e F)^(j-1) ≤ (A S F ^ j).coeff (2*j) := by
  have hs := wt_pos S F (1+j)
  apply le_trans _ (w_word S F j hf hj hb)
  have hnn : 0 ≤ (4 * e F)^(j-1) := by unfold e; positivity
  exact le_mul_of_one_le_left hnn (by omega)

theorem A_good (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F) (hr : 1 < r)
    (hb : r ≤ 2*F+1) (hs : S r) :
    4 * e F ^ r ≤ (A S F ^ r).coeff (2*r) := by
  have hh : heavy S F (1+r) := Or.inr ⟨by omega, by omega, by simpa using hs⟩
  have h := w_word S F r hf (by omega) hb
  have hw : wt S F (1+r) = 2^(20*F+4-2*r) := by
    rw [wt, ite_eq_right (show 1+r ≠ 1 by omega), ite_eq_left hh, Nat.add_sub_cancel_left]
  have hid : (2:ℤ)^(20*F+4-2*r) * 4^(r-1) = 4 * e F := by
    rw [show (4:ℤ) = 2^2 by decide, ← pow_mul, ← pow_add,
      show 20*F+4-2*r+2*(r-1) = 2+20*F by omega, pow_add]
    rfl
  rwa [hw, mul_pow, ← mul_assoc, hid, mul_assoc, ← pow_succ', Nat.sub_add_cancel hr.le] at h

end GateLean
