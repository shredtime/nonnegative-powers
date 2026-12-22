import GateLean.Degree
import GateLean.Gap
import GateLean.Pass
import GateLean.Mixed

/-!
# Universality of the shifted integer construction

All finite tests in this file are *conclusions*.  The only assumptions
on the input are the numerical semigroup axioms and, for the explicit
quantitative branch, the assertion specifying the largest gap.
-/
namespace GateLean
open Polynomial

theorem all_of_one {S : ℕ → Prop} (ha : AdditiveGate S) (h1 : S 1) :
    ∀ n, 0 < n → S n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    by_cases hn : n = 0
    · subst n; exact h1
    · exact ha n 1 (ih (by omega)) h1

theorem frob_exists {S : ℕ → Prop} (hs : Numerical S) (h1 : ¬ S 1) :
    ∃ F, Frob S F := by
  classical
  obtain ⟨b,hb⟩ := hs.2.2
  have h : 1 ≤ b := by
    by_contra! h
    exact h1 (hb _ h)
  let P := fun i => 0 < i ∧ ¬ S i
  refine ⟨Nat.findGreatest P b, ?_⟩
  have hm := Nat.findGreatest_spec (P := P) h ⟨by decide, h1⟩
  refine ⟨hm.1,hm.2,?_⟩
  intro k hk
  by_cases hi : k ≤ b
  · by_contra hn
    exact Nat.findGreatest_is_greatest hk hi ⟨by omega,hn⟩
  · exact hb k (by omega)

theorem explicit_gap (S : ℕ → Prop) (F r : ℕ) (ha : AdditiveGate S)
    (hF : Frob S F) (hr : 0 < r) (hs : ¬ S r) :
    address F r ≤ r * (B S F).natDegree ∧ (B S F ^ r).coeff (address F r) < 0 := by
  have h1 : ¬ S 1 := fun h => hF.2.1 (all_of_one ha h F hF.1)
  have hb : r ≤ F := Nat.le_of_not_gt fun h => hs (hF.2.2 r h)
  have hn := gap_negative S F r ha hF.1 h1 hr hb hs
    (mixed_dom S F r hF.1 hr (by omega))
  refine ⟨?_,hn⟩
  by_contra! h
  exact hn.ne (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le h))

theorem exact_shift (S : ℕ → Prop) (F : ℕ) (hz : ¬ S 0)
    (ha : AdditiveGate S) (hF : Frob S F) :
    (∀ n, Gate (B S F) n ↔ S n) ∧ (∀ n, S n → Strict (B S F ^ n)) := by
  have h1 : ¬ S 1 := fun h => hF.2.1 (all_of_one ha h F hF.1)
  apply exact_of_tests hz hF.2.2
  · intro n hs hn hb
    have hn' : 1 < n := by
      by_contra! h
      exact h1 ((show n = 1 by omega) ▸ hs)
    exact pass_strict S F n hF.1 hn' hb hs (mixed_dom S F n hF.1 hn hb)
      (T_strict S F hF.1) ((B_degree S F hF.1).trans (T_degree S F hF.1).symm)
  · intro n hn _ hs
    exact ⟨address F n, explicit_gap S F n ha hF hn hs⟩

/-- The full quantitative statement for a prescribed largest positive gap.
Every index bound is on the specified integer polynomial itself. -/
theorem quantitative (S : ℕ → Prop) (F : ℕ) (hz : ¬ S 0)
    (ha : AdditiveGate S) (hF : Frob S F) :
    (B S F).Monic ∧ 0 < (B S F).natDegree ∧ (B S F).coeff 0 = 1 ∧
    (B S F).natDegree = 10*F*(300*F+1)-1 ∧
    (∀ k, |(B S F).coeff k| ≤ 5 * 2^(320*F)) ∧
    (∀ n, Gate (B S F) n ↔ S n) ∧
    (∀ n, S n → ∀ k ≤ n*(B S F).natDegree, 0 < (B S F ^ n).coeff k) ∧
    (∀ r, 0 < r → ¬ S r →
      address F r ≤ r * (B S F).natDegree ∧ (B S F ^ r).coeff (address F r) < 0) := by
  have hf := hF.1
  have deg : (B S F).natDegree = 10*F*(300*F+1)-1 := by
    rw [B_degree S F hf, d, N, show 3*(100*F)=300*F by ring]
  have dp : 0 < (B S F).natDegree := by
    rw [deg]
    have hh := Nat.mul_le_mul (show 10 ≤ 10*F by omega) (show 1 ≤ 300*F+1 by omega)
    omega
  obtain ⟨hgate,hstrict⟩ := exact_shift S F hz ha hF
  refine ⟨B_monic S F hf, dp, B_zero S F hf, deg, ?_, hgate, ?_, ?_⟩
  · intro k
    have ht := B_height S F k hf
    rw [e, N, mul_assoc, ← pow_add, show 20*F+3*(100*F)=320*F by ring] at ht
    exact ht
  · intro n hn k hk
    apply hstrict n hn
    rwa [natDegree_pow]
  · exact fun r => explicit_gap S F r ha hF

def Represents (S : ℕ → Prop) (p : ℤ[X]) : Prop :=
  p.Monic ∧ 0 < p.natDegree ∧ p.coeff 0 = 1 ∧
  (∀ n, Gate p n ↔ S n) ∧
  (∀ n, S n → ∀ k ≤ n*p.natDegree, 0 < (p^n).coeff k)

theorem full_gate (S : ℕ → Prop) (hz : ¬ S 0) (ha : AdditiveGate S) (h1 : S 1) :
    Represents S (1+X) := by
  have hd : (1 + X : ℤ[X]).natDegree = 1 := by
    rw [add_comm]; simp
  refine ⟨?_, by omega, by simp, ?_, ?_⟩
  · rw [add_comm]; simpa using monic_X_add_C (1 : ℤ)
  · intro n
    refine ⟨fun hn => all_of_one ha h1 n hn.1, fun hn => ⟨?_,?_⟩⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; exact hz hn)
    · intro k
      rw [coeff_one_add_X_pow]
      exact Int.natCast_nonneg _
  · intro n _ k hk
    rw [hd, mul_one] at hk
    rw [coeff_one_add_X_pow]
    exact_mod_cast Nat.choose_pos hk

/-- Every cofinite additive set of positive integers is the exact gate of a
nonconstant monic integer polynomial with unit constant and strictly positive
permitted powers. -/
theorem universality (S : ℕ → Prop) (hs : Numerical S) :
    ∃ p : ℤ[X], Represents S p := by
  by_cases h1 : S 1
  · exact ⟨_,full_gate S hs.1 hs.2.1 h1⟩
  obtain ⟨F,hF⟩ := frob_exists hs h1
  obtain ⟨hm,hp,hc,_,_,hg,hstrict,_⟩ := quantitative S F hs.1 hs.2.1 hF
  exact ⟨B S F,hm,hp,hc,hg,hstrict⟩

end GateLean
