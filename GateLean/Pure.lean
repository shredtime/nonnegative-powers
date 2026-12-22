import GateLean.Defs

/-!
# Pure signed powers

Compare the shifted row of length 2u with the row of length 6u. No division
is needed, even at the edge of the support. The lower-half estimate follows
by descending induction, then the two row symmetries cover the other half.
-/

namespace GateLean
open Polynomial

private theorem ratio_step (u i : ℕ) (hi : i < u) :
    (6*u-(2*u+i)) * (i+1) ≤ (2*u-i) * (2*u+i+1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ u from hi)
  subst u
  rw [show 6*(i+1+m)-(2*(i+1+m)+i)=3*i+4+4*m by omega,
      show 2*(i+1+m)-i=i+2+2*m by omega]
  calc
    _ ≤ (3*i+4+4*m)*(i+1) + 2*(i+1+m)*(1+2*m) := Nat.le_add_right ..
    _ = _ := by ring

private theorem lower_half (u i : ℕ) (hu : 0 < u) (hi : i ≤ u) :
    4^(2*u) * Nat.choose (2*u) i ≤ 2 * Nat.choose (6*u) (2*u+i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [show 6*u=2*(3*u) by omega, show 2*u+u=3*u by omega]
    exact (central_factor hu).2
  | of_succ j hj ih =>
    have hsmall := Nat.choose_succ_right_eq (2*u) j
    have hlarge := Nat.choose_succ_right_eq (6*u) (2*u+j)
    rw [← Nat.add_assoc] at ih
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*u-j)*(2*u+j+1) from
      Nat.mul_pos (by omega) (by omega))
    calc
      _ = 4^(2*u) * (Nat.choose (2*u) j * (2*u-j)) * (2*u+j+1) := by ring
      _ = (4^(2*u) * Nat.choose (2*u) (j+1)) * ((2*u+j+1)*(j+1)) := by
        rw [← hsmall]
        ring
      _ ≤ (2 * Nat.choose (6*u) (2*u+j+1)) * ((2*u+j+1)*(j+1)) :=
        Nat.mul_le_mul_right _ ih
      _ = 2 * (Nat.choose (6*u) (2*u+j+1) * (2*u+j+1)) * (j+1) := by ring
      _ = (2 * Nat.choose (6*u) (2*u+j)) * ((6*u-(2*u+j)) * (j+1)) := by
        rw [hlarge]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ratio_step u j hj)

theorem signed_row (u i : ℕ) (hu : 0 < u) :
    4^(2*u) * Nat.choose (2*u) i ≤ 2 * Nat.choose (6*u) (2*u+i) := by
  by_cases hi : i ≤ u
  · exact lower_half u i hu hi
  by_cases hj : i ≤ 2*u
  · have h := lower_half u (2*u-i) hu (by omega)
    rw [Nat.choose_symm hj, show 2*u+(2*u-i)=6*u-(2*u+i) by omega,
        Nat.choose_symm (by omega)] at h
    exact h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero]
    exact Nat.zero_le _

private theorem R_pow_even (n r u : ℕ) (h : n*r = 2*u) :
    R n ^ r = C (4^(2*u)) * (X^(2*u) * (X + C (-1))^(2*u)) := by
  have ht : ((1-X : ℤ[X])^(2*u)) = (X + C (-1))^(2*u) := by
    rw [pow_mul, pow_mul]
    congr 1
    simp only [map_neg,map_one]
    ring
  simp only [R,mul_pow,← C_pow,← pow_mul,h,ht,mul_assoc]

/-- The coefficientwise comparison includes every natural index. -/
theorem pure_dom (n r : ℕ) (hn : 0 < n) (he : 2 ∣ n) (hr : 0 < r) :
    Dom (R n ^ r) (C 2 * P n ^ r) := by
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left he r
  have hp : 0 < u := by have := Nat.mul_pos hn hr; omega
  intro i
  rw [R_pow_even n r u hu, P, ← pow_mul, Nat.mul_assoc 3, hu,
      show 3*(2*u)=6*u by omega, coeff_C_mul, coeff_C_mul,
      coeff_one_add_X_pow, coeff_X_pow_mul']
  split_ifs with hi
  · rw [coeff_X_add_C_pow, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg,
       abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
       abs_of_nonneg (by positivity)]
    have hs := signed_row u (i-2*u) hp
    rw [Nat.add_sub_of_le hi] at hs
    exact_mod_cast hs
  · simp

/-- The next coefficient after the central maximum has strict negative sign.
Here u = 50Fr is even and positive, so 2u - (u + 1) is odd. -/
theorem pure_neg (F r : ℕ) (hf : 0 < F) (hr : 0 < r) :
    2 * (R (N F) ^ r).coeff (3*(50*F*r)+1) ≤ -(Nat.centralBinom (3*(50*F*r)) : ℤ) := by
  let u := 50*F*r
  have hu : 0 < u := by unfold u; positivity
  have h : N F * r = 2*u := by unfold N u; ring
  have hu2 : u = 2*(25*F*r) := by unfold u; ring
  have hs : (-1 : ℤ)^(2*u-(u+1)) = -1 := by
    rw [show 2*u-(u+1) = 2*(25*F*r-1)+1 by omega, pow_succ, pow_mul]
    norm_num
  change 2 * (R (N F) ^ r).coeff (3*u+1) ≤ -(Nat.centralBinom (3*u) : ℤ)
  rw [R_pow_even (N F) r u h, show 3*u+1 = u+1+2*u by omega, coeff_C_mul,
      coeff_X_pow_mul, coeff_X_add_C_pow, hs, neg_one_mul, mul_neg, mul_neg,
      neg_le_neg_iff]
  exact_mod_cast adjacent_witness hu

end GateLean
