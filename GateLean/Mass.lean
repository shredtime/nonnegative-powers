import GateLean.Weights

/-!
# Evaluation reserves in the shifted layout

Keep the original labels of the heavy polynomial, including the shift by one.
The gap excludes the generator one. This is essential for the tail to start
at label three. Every power of two below has a natural exponent.
-/
namespace GateLean
open Polynomial
noncomputable section

open Classical in
def hwt (S : ℕ → Prop) (F i : ℕ) : ℤ :=
  if heavy S F i then wt S F i else 0

def H (S : ℕ → Prop) (F : ℕ) : ℤ[X] :=
  ∑ a ∈ Finset.range (d F), C (hwt S F a) * X^a

theorem H_coeff (S : ℕ → Prop) (F k : ℕ) :
    (H S F).coeff k = if k < d F then hwt S F k else 0 := by
  simp [H]

theorem H_nn (S : ℕ → Prop) (F : ℕ) : CoeffNN (H S F) := by
  intro k
  rw [H_coeff]
  unfold hwt
  split_ifs <;> first | exact le_rfl | exact (wt_pos S F k).le

theorem H_le (S : ℕ → Prop) (F : ℕ) : LeC (H S F) (A S F) := by
  intro k
  rw [H_coeff, A_coeff]
  unfold hwt
  split_ifs <;> first | exact le_rfl | exact (wt_pos S F k).le

theorem H_supp (S : ℕ → Prop) (F k : ℕ) (h : (H S F).coeff k ≠ 0) :
    heavy S F k := by
  by_contra hn
  apply h
  simp [H_coeff, hwt, hn]

theorem H_eval (S : ℕ → Prop) (F : ℕ) (a : ℤ) :
    (H S F).eval a = ∑ i ∈ Finset.range (d F), hwt S F i * a^i := by
  simp [H, eval_finsetSum]

/-- The total filler weight is at most the number of available labels. -/
theorem AH_one (S : ℕ → Prop) (F : ℕ) :
    (A S F).eval 1 - (H S F).eval 1 ≤ (d F : ℤ) := by
  simp only [H_eval, A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ Finset.range (d F), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : heavy S F i
      · simp [hwt, h]
      · have h' : i ≠ 1 := fun he => h (Or.inl he)
        simp [hwt, wt, h, h']
    _ = _ := by simp

private theorem mass_head (S : ℕ → Prop) (F : ℕ) (h1 : ¬ S 1) (z : ℤ) :
    ∑ i ∈ Finset.range 3, hwt S F i * z^i = 4 * e F * z := by
  have h0 : ¬ heavy S F 0 := by simp [heavy]
  have hy : heavy S F 1 := Or.inl rfl
  have h2 : ¬ heavy S F 2 := by simp [heavy, h1]
  simp [Finset.sum_range_succ, hwt, h0, hy, h2, wt]

private theorem mass_point (S : ℕ → Prop) (F i : ℕ) (hi : 3 ≤ i) :
    hwt S F i ≤ 2^(20*F+6-2*i) := by
  have hne : i ≠ 1 := by omega
  by_cases h : heavy S F i
  · rw [hwt, ite_eq_left h, wt, ite_eq_right hne, ite_eq_left h,
        show 20*F+4-2*(i-1) = 20*F+6-2*i by omega]
  · rw [hwt, ite_eq_right h]
    positivity

/-- A decreasing reserve for the tail at two. At step k it halves and
the amount spent bounds the newly added summand. -/
private theorem mass_two_aux (S : ℕ → Prop) (F : ℕ) (h1 : ¬ S 1)
    (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 10*F) :
    (∑ i ∈ Finset.range k, hwt S F i * 2^i) + 2^(20*F+7-k) ≤ 24 * e F := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [mass_head S F h1, show 20*F+7-3=20*F+4 by omega, pow_add]
    unfold e
    exact le_of_eq (by ring)
  | succ k hk ih =>
    specialize ih (by omega)
    have h := mul_le_mul_of_nonneg_right (mass_point S F k hk)
      (show (0:ℤ) ≤ 2^k by positivity)
    rw [← pow_add, show 20*F+6-2*k+k=20*F+6-k by omega] at h
    rw [show 20*F+7-k=20*F+6-k+1 by omega, pow_succ] at ih
    rw [Finset.sum_range_succ, show 20*F+7-(k+1)=20*F+6-k by omega]
    omega

theorem H_two (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) (h1 : ¬ S 1) :
    (H S F).eval 2 ≤ 24 * e F := by
  have h := mass_two_aux S F h1 (d F) (by unfold d; omega) le_rfl
  rw [H_eval]
  exact (le_add_of_nonneg_right (by positivity)).trans h

/-- For the sum at one use three times the partial sum. The reserve
drops by a factor of four, so all quantities remain integers. -/
private theorem mass_one_aux (S : ℕ → Prop) (F : ℕ) (h1 : ¬ S 1)
    (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 10*F) :
    3 * (∑ i ∈ Finset.range k, hwt S F i) + 2^(20*F+8-2*k) ≤ 16 * e F := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := mass_head S F h1 1
    simp only [one_pow, mul_one] at h
    rw [h, show 20*F+8-2*3=20*F+2 by omega, pow_add]
    unfold e
    exact le_of_eq (by ring)
  | succ k hk ih =>
    specialize ih (by omega)
    have h := mass_point S F k hk
    rw [show 20*F+8-2*k=20*F+6-2*k+2 by omega, pow_add] at ih
    rw [Finset.sum_range_succ, show 20*F+8-2*(k+1)=20*F+6-2*k by omega]
    omega

theorem A_one (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) (h1 : ¬ S 1) :
    (A S F).eval 1 ≤ 6 * e F := by
  have h := mass_one_aux S F h1 (d F) (by unfold d; omega) le_rfl
  have hH : 3 * (H S F).eval 1 ≤ 16 * e F := by
    simp only [H_eval, one_pow, mul_one]
    exact (le_add_of_nonneg_right (by positivity)).trans h
  have he : ((20*F : ℕ) : ℤ) < e F := by
    unfold e
    exact_mod_cast (Nat.lt_two_pow_self (n := 20*F))
  have hd := AH_one S F
  unfold d at hd
  omega

end
end GateLean
