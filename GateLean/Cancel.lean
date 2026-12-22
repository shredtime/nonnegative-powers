import GateLean.Order

/- A coefficient certificate of degree six. Extract one paired copy of
the positive and the alternating factors before bounding absolute values. -/
namespace GateLean
open Polynomial

theorem cancel_step :
    Dom (C 3 * ((1+X)^3 * (C 4 * X * (1-X)))) (C 2 * (1+X)^6) := by
  have hx : C (3 : ℤ) * ((1+X)^3 * (C 4 * X * (1-X))) =
      C 12 * X^1 + C 24 * X^2 + C (-24) * X^4 + C (-12) * X^5 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hx]
  intro k
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one_add_X_pow]
  by_cases h₁ : k = 1
  · subst k
    norm_num [Nat.choose]
  by_cases h₂ : k = 2
  · subst k
    norm_num [Nat.choose]
  by_cases h₄ : k = 4
  · subst k
    norm_num [Nat.choose]
  by_cases h₅ : k = 5
  · subst k
    norm_num [Nat.choose]
  simp only [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₄, ite_eq_right h₅, mul_zero, add_zero, abs_zero]
  positivity

theorem cancel_dom (n : ℕ) :
    Dom (C (3^n) * (P n * R n)) (C (2^n) * P n ^ 2) := by
  have h := cancel_step.pow n
  simp only [mul_pow, ← map_pow, ← pow_mul] at h
  unfold P R
  rw [← pow_mul, show 3*n*2 = 6*n by omega]
  exact h

end GateLean
