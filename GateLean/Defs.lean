import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Foundations adapted from the independent Extraction XIII pilot. -/
namespace GateLean
open Polynomial

def CoeffNN (P : ℤ[X]) : Prop := ∀ i, 0 ≤ P.coeff i
def Strict (P : ℤ[X]) : Prop := ∀ i ≤ P.natDegree, 0 < P.coeff i
def Gate (B : ℤ[X]) (r : ℕ) : Prop := 0 < r ∧ CoeffNN (B ^ r)
def Beyond (S : ℕ → Prop) (F : ℕ) : Prop := ∀ n, F < n → S n

theorem coeffNN_mul {P Q : ℤ[X]} (hp : CoeffNN P) (hq : CoeffNN Q) :
    CoeffNN (P * Q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (hp _) (hq _))

theorem gate_add {B : ℤ[X]} {m n : ℕ} (hm : Gate B m) (hn : Gate B n) :
    Gate B (m+n) := by
  refine ⟨Nat.add_pos_left hm.1 n, ?_⟩
  rw [pow_add]
  exact coeffNN_mul hm.2 hn.2

theorem strict_nn {P : ℤ[X]} (hp : Strict P) : CoeffNN P := by
  intro k
  by_cases h : k ≤ P.natDegree
  · exact (hp k h).le
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)]

theorem strict_mul {P Q : ℤ[X]} (hp : Strict P) (hq : Strict Q) :
    Strict (P * Q) := by
  intro k hk
  have hlo : k ≤ P.natDegree + Q.natDegree := le_trans hk natDegree_mul_le
  let i := min k P.natDegree
  have h₁ : i ≤ P.natDegree := min_le_right ..
  have h₂ : k - i ≤ Q.natDegree := by unfold i; omega
  rw [coeff_mul]
  refine Finset.sum_pos' (fun _ _ ↦ mul_nonneg (strict_nn hp _) (strict_nn hq _)) ?_
  refine ⟨(i,k-i), ?_, mul_pos (hp i h₁) (hq (k-i) h₂)⟩
  exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (min_le_left k P.natDegree))

/-- Propagate a finite positive-generator certificate to every admitted exponent. -/
theorem finite_generators {S : ℕ → Prop} {F : ℕ} (h : Beyond S F)
    (P : ℕ → Prop)
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hgen : ∀ n, S n → 0 < n → n ≤ 2*F+1 → P n) :
    ∀ n, S n → 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hn'
    by_cases hs : n ≤ 2*F+1
    · exact hgen n hn hn' hs
    · have ha := hgen (F+1) (h _ (by omega)) (by omega) (by omega)
      have hb := ih (n-(F+1)) (by omega) (h _ (by omega)) (by omega)
      simpa only [Nat.add_sub_of_le (show F+1 ≤ n by omega)]
        using hadd _ _ ha hb

/-- Only finitely many exponents occur in the input tests. -/
theorem exact_of_tests {S : ℕ → Prop} {F : ℕ} {B : ℤ[X]}
    (hz : ¬ S 0) (h : Beyond S F)
    (good : ∀ n, S n → 0 < n → n ≤ 2*F+1 → Strict (B^n))
    (bad : ∀ n, 0 < n → n ≤ F → ¬ S n →
       ∃ k ≤ n * B.natDegree, (B^n).coeff k < 0) :
    (∀ n, Gate B n ↔ S n) ∧ (∀ n, S n → Strict (B^n)) := by
  have hall : ∀ n, S n → Strict (B^n) := by
    intro n hn
    apply finite_generators h (fun j ↦ Strict (B^j)) _ good n hn
    · exact Nat.pos_of_ne_zero (fun he ↦ hz (he ▸ hn))
    · intro a b ha hb
      rw [pow_add]
      exact strict_mul ha hb
  refine ⟨?_,hall⟩
  intro n
  constructor
  · intro hn
    by_cases hs : S n
    · exact hs
    · have hle : n ≤ F := Nat.le_of_not_gt (fun hn' ↦ hs (h _ hn'))
      obtain ⟨k,_,hk⟩ := bad n hn.1 hle hs
      exact False.elim ((not_lt_of_ge (hn.2 k)) hk)
  · intro hs
    exact ⟨Nat.pos_of_ne_zero (fun he ↦ hz (he ▸ hs)),strict_nn (hall n hs)⟩

/-- A heavy tuple has weight label r+u, with u=0 or u a sum of positive generators.
The test at 2r modulo d forces a full carry for every forbidden r. -/
theorem shifted_carry {S : ℕ → Prop} {r u d k b : ℕ}
    (hr : 0 < r) (hlt : r < d) (hs : ¬ S r) (hu : u = 0 ∨ S u)
    (hw : d*k + (r+u) = d*b + 2*r) :
    r+d ≤ u := by
  have hne : u ≠ r := by
    intro he
    rcases hu with h|h
    · omega
    · exact hs (he ▸ h)
  rcases Nat.lt_trichotomy k b with h|h|h
  · have ht := Nat.mul_le_mul_left d (show k + 1 ≤ b by omega)
    rw [Nat.mul_succ] at ht
    omega
  · subst k
    omega
  · have ht := Nat.mul_le_mul_left d (show b + 1 ≤ k by omega)
    rw [Nat.mul_succ] at ht
    omega


/-- Natural-number form of the central-binomial comparison, without square roots. -/
theorem central_window (u t : ℕ) :
    Nat.centralBinom (u+t) ≤ 4^t * Nat.centralBinom u ∧
    u * (4^t * Nat.centralBinom u)^2 ≤ (u+t) * (Nat.centralBinom (u+t))^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc u t 1, pow_succ]
    generalize u+t=n at ih ⊢
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
      rw [Nat.succ_mul_centralBinom_succ]
      calc
        _ ≤ ((n+1)*4) * (4^t * Nat.centralBinom u) :=
          Nat.mul_le_mul (by omega) ih.1
        _ = _ := by ring
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
      calc
        _ = ((n+1)*16) * (u * (4^t * Nat.centralBinom u)^2) := by ring
        _ ≤ ((n+1)*16) * (n * (Nat.centralBinom n)^2) := Nat.mul_le_mul_left _ ih.2
        _ ≤ (2 * (2*n+1)*Nat.centralBinom n)^2 := by
          conv_rhs =>
            rw [show (2 * (2*n+1)*Nat.centralBinom n)^2 =
              ((n+1)*16) * (n * (Nat.centralBinom n)^2) + 4*(Nat.centralBinom n)^2 by ring]
          exact Nat.le_add_right ..
        _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

theorem central_factor {u : ℕ} (h : 0 < u) :
    Nat.centralBinom (3*u) ≤ 4^(2*u) * Nat.centralBinom u ∧
    4^(2*u) * Nat.centralBinom u ≤ 2 * Nat.centralBinom (3*u) := by
  have hw := central_window u (2*u)
  rw [show u+2*u=3*u by omega] at hw
  refine ⟨hw.1,?_⟩
  have hk := Nat.le_of_mul_le_mul_left
      (hw.2.trans_eq (show 3*u * Nat.centralBinom (3*u)^2 =
          u * (3 * Nat.centralBinom (3*u)^2) by ring)) h
  by_contra! hbad
  have hsq := Nat.pow_lt_pow_left hbad (show 2 ≠ 0 by decide)
  rw [mul_pow] at hsq
  omega

theorem adjacent_witness {u : ℕ} (h : 0 < u) :
    Nat.centralBinom (3*u) ≤ 2 * (4^(2*u) * Nat.choose (2*u) (u+1)) := by
  have ht := Nat.choose_succ_right_eq (2*u) u
  rw [show 2*u-u=u by omega] at ht
  have hn : Nat.centralBinom u ≤ 2 * Nat.choose (2*u) (u+1) := by
    apply Nat.le_of_mul_le_mul_right _ h
    rw [Nat.centralBinom_eq_two_mul_choose, ← ht, Nat.mul_assoc, ← Nat.mul_assoc 2]
    calc
      _ ≤ Nat.choose (2*u) (u+1) * (2*u) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact (central_factor h).1.trans
    ((Nat.mul_le_mul_left _ hn).trans_eq (by ring))

noncomputable section

def AdditiveGate (S : ℕ → Prop) : Prop := ∀ i j, S i → S j → S (i+j)
def Numerical (S : ℕ → Prop) : Prop := ¬ S 0 ∧ AdditiveGate S ∧ ∃ F, Beyond S F
def Frob (S : ℕ → Prop) (F : ℕ) : Prop := 0 < F ∧ ¬ S F ∧ Beyond S F
def N (F : ℕ) := 100*F
def d (F : ℕ) := 10*F
def e (F : ℕ) : ℤ := 2^(20*F)
def P (n : ℕ) : ℤ[X] := (1+X)^(3*n)
def R (n : ℕ) : ℤ[X] := C (4^n) * X^n * (1-X)^n
def Dom (p q : ℤ[X]) : Prop := ∀ k, |p.coeff k| ≤ q.coeff k
def LeC (p q : ℤ[X]) : Prop := ∀ k, p.coeff k ≤ q.coeff k
def heavy (S : ℕ → Prop) (F a : ℕ) : Prop :=
  a = 1 ∨ (1 < a ∧ a ≤ 2*F+2 ∧ S (a-1))
open Classical in
def wt (S : ℕ → Prop) (F a : ℕ) : ℤ :=
  if a = 1 then 4 * e F else if heavy S F a then 2^(20*F+4-2*(a-1)) else 1
def A (S : ℕ → Prop) (F : ℕ) : ℤ[X] :=
  ∑ a ∈ Finset.range (d F), C (wt S F a) * X^a
def T (S : ℕ → Prop) (F : ℕ) : ℤ[X] := A S F * expand ℤ (d F) (P (N F))
def U (F : ℕ) : ℤ[X] := C (e F) * X^2 * expand ℤ (d F) (R (N F))
def B (S : ℕ → Prop) (F : ℕ) : ℤ[X] := T S F + U F
def address (F r : ℕ) : ℕ := 2*r + d F * (3*(50*F*r)+1)
end
end GateLean
