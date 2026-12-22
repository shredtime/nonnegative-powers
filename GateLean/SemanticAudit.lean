import GateLean.Universality

/-!
# Statements in the language of the problem
No gate, cofinite predicate or representation wrapper in the first statement.
-/

namespace GateLean
open Polynomial

theorem universal_positive_powers (S : ℕ → Prop)
    (hz : ¬ S 0) (ha : ∀ i j, S i → S j → S (i + j))
    (hc : ∃ b : ℕ, ∀ n, b < n → S n) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧ p.coeff 0 = 1 ∧
      (∀ n, (0 < n ∧ ∀ k : ℕ, 0 ≤ (p ^ n).coeff k) ↔ S n) ∧
      (∀ n, S n → ∀ k : ℕ, k ≤ n * p.natDegree → 0 < (p ^ n).coeff k) :=
  universality S ⟨hz, ha, hc⟩

theorem shifted_positive_powers (S : ℕ → Prop) (F : ℕ)
    (hz : ¬ S 0) (ha : ∀ i j, S i → S j → S (i + j))
    (hp : 0 < F) (hg : ¬ S F) (hc : ∀ n, F < n → S n) :
    (B S F).Monic ∧ 0 < (B S F).natDegree ∧ (B S F).coeff 0 = 1 ∧
    (B S F).natDegree = 10*F*(300*F+1)-1 ∧
    (∀ k : ℕ, |(B S F).coeff k| ≤ 5 * 2^(320*F)) ∧
    (∀ n, (0 < n ∧ ∀ k : ℕ, 0 ≤ (B S F ^ n).coeff k) ↔ S n) ∧
    (∀ n, S n → ∀ k ≤ n*(B S F).natDegree, 0 < (B S F ^ n).coeff k) ∧
    (∀ r, 0 < r → ¬ S r →
       2*r+10*F*(150*F*r+1) ≤ r*(B S F).natDegree ∧
       (B S F ^ r).coeff (2*r+10*F*(150*F*r+1)) < 0) := by
  have heq (r : ℕ) : address F r = 2*r+10*F*(150*F*r+1) := by
    unfold address d
    ring
  simp only [← heq]
  exact quantitative S F hz ha ⟨hp,hg,hc⟩

end GateLean
