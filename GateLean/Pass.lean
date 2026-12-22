import GateLean.Pure
import GateLean.Order
import GateLean.Weights

/-!
# Strict generator powers

At a permitted exponent, one word at label twice the exponent supplies enough
of the positive power to dominate twice the pure signed term at all indices.
This leaves three eighths of the positive power after the mixed-term bound.
-/

namespace GateLean
open Polynomial

private theorem pass_label (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F) (hr : 1 < r)
    (hb : r ≤ 2*F+1) (hs : S r) :
    LeC (C (4 * e F ^ r) * X^(2*r)) (A S F ^ r) := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · subst i
    exact A_good S F r hf hr hb hs
  · exact nn_pow (A_nn S F) r i

private theorem pass_pure (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F) (hr : 1 < r)
    (hb : r ≤ 2*F+1) (hs : S r) :
    Dom (C 2 * U F ^ r) (T S F ^ r) := by
  have hd : 0 < d F := by unfold d; omega
  have hp := (pure_dom (N F) r (by unfold N; omega) (by unfold N; omega) (by omega)).expand hd
  have hP : CoeffNN (expand ℤ (d F) (P (N F) ^ r)) :=
    ((nn_pow (P_nn (N F)) r).dom.expand hd).nn
  have ha := (pass_label S F r hf hr hb hs).mul hP.dom.le hP (nn_pow (A_nn S F) r)
  have hw := coeffNN_mul (nn_C (show 0 ≤ 2 * e F ^ r by unfold e; positivity)) (nn_Xpow (2*r))
  have hu := hw.dom.mul hp
  rw [map_mul (expand ℤ (d F)), expand_C] at hu
  have hi : C (2 * e F ^ r) * X^(2*r) * (C 2 * expand ℤ (d F) (P (N F) ^ r))
      = C (4 * e F ^ r) * X^(2*r) * expand ℤ (d F) (P (N F) ^ r) := by
    rw [show (4:ℤ) = 2 * 2 by decide, map_mul, map_mul, map_mul]
    ring
  rw [hi] at hu
  rw [T, mul_pow, ← map_pow, U, mul_pow, mul_pow, ← C_pow, ← pow_mul, ← map_pow,
      ← mul_assoc, ← mul_assoc, ← map_mul]
  exact hu.trans ha

/-- The mixed absolute bound preserves at least three eighths of the positive power. -/
theorem pass_bound (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F) (hr : 1 < r)
    (hb : r ≤ 2*F+1) (hs : S r)
    (hm : Dom (C 8 * (B S F ^ r - T S F ^ r - U F ^ r)) (T S F ^ r)) :
    LeC (C 3 * T S F ^ r) (C 8 * B S F ^ r) := by
  intro k
  have hu := (pass_pure S F r hf hr hb hs) k
  have h := hm k
  rw [coeff_C_mul, abs_le] at hu
  rw [coeff_C_mul, coeff_sub, coeff_sub, abs_le] at h
  rw [coeff_C_mul, coeff_C_mul]
  omega

private theorem pass_pow_strict {p : ℤ[X]} (hp : Strict p) (r : ℕ) :
    Strict (p^r) := by
  induction r with
  | zero =>
    intro i hi
    simp at hi
    simp [hi]
  | succ r ih =>
    rw [pow_succ]
    exact strict_mul ih hp

/-- Passage is strict on the entire actual degree interval of the generator power. -/
theorem pass_strict (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F) (hr : 1 < r)
    (hb : r ≤ 2*F+1) (hs : S r)
    (hm : Dom (C 8 * (B S F ^ r - T S F ^ r - U F ^ r)) (T S F ^ r))
    (ht : Strict (T S F)) (hd : (B S F).natDegree = (T S F).natDegree) :
    Strict (B S F ^ r) := by
  intro k hk
  have htop : 0 < (T S F).leadingCoeff := ht _ le_rfl
  have hk' : k ≤ (T S F ^ r).natDegree := by
    rw [natDegree_pow' (pow_ne_zero r htop.ne'), ← hd]
    exact hk.trans natDegree_pow_le
  have hpos := pass_pow_strict ht r k hk'
  have h := pass_bound S F r hf hr hb hs hm k
  rw [coeff_C_mul, coeff_C_mul] at h
  omega

end GateLean
