import GateLean.Order

/- A bound for a whole mixed binomial sum from bounds on its individual products.
   All scalars are integers, so there is no loss on clearing denominators. -/
namespace GateLean
open Polynomial

private theorem mix_identity (p q : ℤ[X]) (r : ℕ) (hr : 0 < r) :
    (p+q)^r - p^r - q^r =
    ∑ j ∈ Finset.range (r+1), (C (r.choose j : ℤ)) *
      (if j=0 ∨ j=r then 0 else q^j * p^(r-j)) := by
  let s := Finset.range (r+1)
  have h₀ : ∑ j ∈ s, (if j=0 then p^r else 0) = p^r := by
    rw [Finset.sum_ite_eq']
    simp [s]
  have h₁ : ∑ j ∈ s, (if j=r then q^r else 0) = q^r := by
    rw [Finset.sum_ite_eq']
    simp [s]
  rw [add_comm p q, add_pow, ← h₀, ← h₁, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=0
  · subst j
    simp [Nat.ne_of_lt hr]
  by_cases h' : j=r
  · subst j
    simp [Nat.ne_of_gt hr]
  simp only [h,h',or_self,ite_false,sub_zero,map_natCast]
  exact mul_comm _ _

private theorem mix_sum_dom {f g : ℕ → ℤ[X]} (s : Finset ℕ)
    (h : ∀ j ∈ s, Dom (f j) (g j)) : Dom (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem mix_sum (p q : ℤ[X]) (r : ℕ) (hr : 0 < r) (hp : CoeffNN p)
    (h : ∀ j, 0 < j → j < r →
      Dom (C ((2:ℤ)^r * 8) * (q^j * p^(r-j))) (p^r)) :
    Dom (C 8 * ((p+q)^r - p^r - q^r)) (p^r) := by
  let w (j : ℕ) : ℤ[X] := if j=0 ∨ j=r then 0 else q^j * p^(r-j)
  have hw : ∀ j ∈ Finset.range (r+1), Dom
      (C ((2:ℤ)^r*8) * (C (r.choose j : ℤ) * w j)) (C (r.choose j : ℤ) * p^r) := by
    intro j hj
    rw [mul_left_comm]
    apply (nn_C (Int.natCast_nonneg _)).dom.mul
    unfold w
    split
    · intro k
      rw [mul_zero, coeff_zero, abs_zero]
      exact nn_pow hp r k
    · rename_i hne
      rw [Finset.mem_range] at hj
      exact h j (by omega) (by omega)
  have H := mix_sum_dom _ hw
  have hs : ∑ j ∈ Finset.range (r+1), (r.choose j : ℤ) = (2:ℤ)^r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, hs] at H
  rw [mix_identity _ _ _ hr]
  intro k
  specialize H k
  rw [map_mul, mul_assoc, coeff_C_mul, coeff_C_mul (p^r), abs_mul,
    abs_of_pos (pow_pos (by decide : (0:ℤ)<2) r)] at H
  exact le_of_mul_le_mul_left H (pow_pos (by decide : (0:ℤ) < 2) r)

/-- The fixed integral scalar needed at each of the mixed products. -/
theorem mix_scalar (F r : ℕ) (hf : 0 < F) (hb : r ≤ 2*F+1) :
    ((2:ℤ)^r*8) * (2^(N F)*e F) ≤ 3^(N F) := by
  have hN : N F = 2 * (50*F) := by unfold N; omega
  calc
    _ = (2:ℤ)^(r+3+(N F+20*F)) := by
      unfold e
      rw [pow_add, pow_add, pow_add]
      ring
    _ ≤ (2:ℤ)^(3*(50*F)) := pow_le_pow_right₀ (by decide) (by omega)
    _ = ((2:ℤ)^3)^(50*F) := pow_mul _ _ _
    _ ≤ ((3:ℤ)^2)^(50*F) := pow_le_pow_left₀ (by decide) (by decide) _
    _ = _ := by rw [← pow_mul, ← hN]

theorem mix_clear {p q : ℤ[X]} {w v t z : ℤ}
    (hw : 0 < w) (hz : 0 < z) (hv : 0 < v) (ht : 0 < t)
    (h : Dom (C (w*v) * p) (C (w*z) * q)) (hs : t*z ≤ v) :
    Dom (C t * p) q := by
  intro k
  specialize h k
  rw [coeff_C_mul, coeff_C_mul, abs_mul, abs_of_pos (mul_pos hw hv),
      mul_assoc, mul_assoc] at h
  have h₁ := le_of_mul_le_mul_left h hw
  rw [coeff_C_mul, abs_mul, abs_of_pos ht]
  apply le_of_mul_le_mul_left _ hz
  rw [← mul_assoc, mul_comm z t]
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans h₁

end GateLean
