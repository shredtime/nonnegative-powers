import GateLean.Defs

/- Pointwise order on coefficients and domination of their absolute values.
No order on the polynomial ring is inferred from its values. -/
namespace GateLean
open Polynomial

variable {p q r s : ℤ[X]}

theorem CoeffNN.dom (a : CoeffNN p) : Dom p p := by
  intro k
  exact (abs_of_nonneg (a k)).le

theorem Dom.nn (a : Dom p q) : CoeffNN q :=
  fun k ↦ (abs_nonneg _).trans (a k)

theorem Dom.trans (a : Dom p q) (b : LeC q r) : Dom p r :=
  fun k ↦ (a k).trans (b k)

theorem Dom.le (a : Dom p q) : LeC p q :=
  fun k ↦ (le_abs_self _).trans (a k)

theorem Dom.mul (a : Dom p q) (b : Dom r s) : Dom (p*r) (q*s) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul (a _) (b _) (abs_nonneg _) (a.nn _)

theorem Dom.add (a : Dom p q) (b : Dom r s) : Dom (p+r) (q+s) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (a k) (b k))

theorem nn_C {c : ℤ} (hc : 0 ≤ c) : CoeffNN (C c) := by
  intro k
  rw [coeff_C]
  split
  · exact hc
  · exact le_rfl

theorem nn_Xpow (k : ℕ) : CoeffNN ((X : ℤ[X])^k) := by
  intro j
  rw [coeff_X_pow]
  split <;> norm_num

theorem P_nn (n : ℕ) : CoeffNN (P n) := by
  intro k
  rw [P, coeff_one_add_X_pow]
  exact Int.natCast_nonneg _

theorem Dom.pow (a : Dom p q) (n : ℕ) : Dom (p^n) (q^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa using (nn_Xpow 0).dom
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul a

theorem nn_pow (a : CoeffNN p) (n : ℕ) : CoeffNN (p^n) :=
  (a.dom.pow n).nn

theorem Dom.expand (a : Dom p q) {d : ℕ} (hd : 0 < d) :
    Dom (Polynomial.expand ℤ d p) (Polynomial.expand ℤ d q) := by
  intro k
  rw [coeff_expand hd, coeff_expand hd]
  split
  · exact a _
  · simp

theorem LeC.trans (a : LeC p q) (b : LeC q r) : LeC p r :=
  fun k ↦ (a k).trans (b k)

theorem LeC.add (a : LeC p q) (b : LeC r s) : LeC (p+r) (q+s) := by
  intro k
  rw [coeff_add, coeff_add]
  exact add_le_add (a k) (b k)

theorem LeC.mul (a : LeC p q) (b : LeC r s) (hr : CoeffNN r) (hq : CoeffNN q) :
    LeC (p*r) (q*s) := by
  intro k
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul (a _) (b _) (hr _) (hq _)

theorem LeC.expand (a : LeC p q) {d : ℕ} (hd : 0 < d) :
    LeC (Polynomial.expand ℤ d p) (Polynomial.expand ℤ d q) := by
  intro k
  rw [coeff_expand hd, coeff_expand hd]
  split
  · exact a _
  · exact le_rfl

theorem LeC.mono_C (a : LeC p q) {c : ℤ} (hc : 0 ≤ c) : LeC (C c * p) (C c * q) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul]
  exact mul_le_mul_of_nonneg_left (a k) hc

theorem LeC.pow (a : LeC p q) (hp : CoeffNN p) (n : ℕ) : LeC (p^n) (q^n) :=
  ((hp.dom.trans a).pow n).le

end GateLean
