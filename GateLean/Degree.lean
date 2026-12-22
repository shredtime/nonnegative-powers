import GateLean.Weights

/-!
The positive part of A.10 has exactly one label at each residue.
Consequently its support, degree and coefficient height can be read
directly from a single binomial row. The signed summand lies strictly
between the two endpoint coefficients.
-/

namespace GateLean
open Polynomial

/-- No carries occur in the first power of the shifted construction. -/
theorem T_at (S : ℕ → Prop) (F a h : ℕ) (ha : a < d F) :
    (T S F).coeff (a + d F * h) = wt S F a * (Nat.choose (3*N F) h : ℤ) := by
  have hd : 0 < d F := Nat.zero_lt_of_lt ha
  rw [T, coeff_mul, Finset.sum_eq_single (a, d F * h)]
  · dsimp
    rw [A_coeff, ite_eq_left ha, coeff_expand_mul' hd, P, coeff_one_add_X_pow]
  · rintro ⟨i, j⟩ hij hne
    have he : i + j = a + d F * h := Finset.mem_antidiagonal.mp hij
    dsimp
    rw [A_coeff, coeff_expand hd]
    by_cases hi : i < d F
    · by_cases hj : d F ∣ j
      · obtain ⟨q, hq⟩ := hj
        have hres := congrArg (fun x => x % d F) he
        change (i+j) % d F = (a+d F*h) % d F at hres
        rw [hq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ha] at hres
        apply False.elim
        apply hne
        exact Prod.ext hres (by dsimp; omega)
      · rw [ite_eq_right hj, mul_zero]
    · rw [ite_eq_right hi, zero_mul]
  · exact fun h => False.elim (h (Finset.mem_antidiagonal.mpr rfl))

theorem T_coeff (S : ℕ → Prop) (F k : ℕ) (hf : 0 < F) :
    (T S F).coeff k = wt S F (k % d F) * (Nat.choose (3*N F) (k / d F) : ℤ) := by
  have hd : 0 < d F := by unfold d; omega
  have h := T_at S F (k % d F) (k / d F) (Nat.mod_lt k hd)
  rw [Nat.mod_add_div] at h
  exact h

private theorem T_last (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) :
    (T S F).coeff (d F * (3*N F+1) - 1) = 1 := by
  have hd : 0 < d F := by unfold d; omega
  have hx : d F - 1 < d F := by omega
  have hl : d F - 1 ≠ 1 := by unfold d; omega
  have hh : ¬ heavy S F (d F - 1) := by unfold heavy d; omega
  have hr : d F * (3*N F+1) - 1 = (d F - 1) + d F * (3*N F) := by
    rw [Nat.mul_succ]
    omega
  rw [hr, T_at S F _ _ hx, Nat.choose_self, wt, ite_eq_right hl, ite_eq_right hh]
  simp

theorem T_degree (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) :
    (T S F).natDegree = d F * (3*N F+1) - 1 := by
  have hd : 0 < d F := by unfold d; omega
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [T_last S F hf]; decide)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hdiv : 3*N F < k / d F := by
    by_contra! h
    have ht : k / d F < 3*N F + 1 := by omega
    have hx := (Nat.div_lt_iff_lt_mul hd).mp ht
    rw [Nat.mul_comm] at hx
    omega
  rw [T_coeff S F k hf, Nat.choose_eq_zero_of_lt hdiv, Nat.cast_zero, mul_zero]

theorem T_strict (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) : Strict (T S F) := by
  intro k hk
  rw [T_degree S F hf] at hk
  have hd : 0 < d F := by unfold d; omega
  have ht : 0 < d F * (3*N F+1) := Nat.mul_pos hd (Nat.succ_pos _)
  have hu : k / d F < 3*N F+1 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.mul_comm]
    omega
  rw [T_coeff S F k hf]
  exact mul_pos (wt_pos S F _) (by exact_mod_cast Nat.choose_pos (n := 3*N F) (k := k / d F) (by omega))

private theorem U_before_last (F : ℕ) (hf : 0 < F) :
    (U F).natDegree < d F * (3*N F+1) - 1 := by
  have hd : 10 ≤ d F := by unfold d; omega
  have hr : (R (N F)).natDegree ≤ N F + N F := by
    unfold R
    apply natDegree_mul_le_of_le
    · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
    · exact natDegree_pow_le.trans (by
        have : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
        simpa using Nat.mul_le_mul_left (N F) this)
  have hu : (U F).natDegree ≤ 2 + ((N F + N F) * d F) := by
    unfold U
    apply natDegree_mul_le_of_le
    · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
    · rw [natDegree_expand]
      exact Nat.mul_le_mul_right _ hr
  apply lt_of_le_of_lt hu
  rw [Nat.mul_comm (d F), Nat.add_mul, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc 3]
  omega

theorem B_degree (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) :
    (B S F).natDegree = d F * (3*N F+1) - 1 := by
  have hu := U_before_last F hf
  rw [← T_degree S F hf] at hu
  rw [B, natDegree_add_eq_left_of_natDegree_lt hu, T_degree S F hf]

theorem B_monic (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) : (B S F).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one _ (B_degree S F hf).le
  rw [B, coeff_add, T_last S F hf, coeff_eq_zero_of_natDegree_lt (U_before_last F hf),
      add_zero]

theorem B_zero (S : ℕ → Prop) (F : ℕ) (hf : 0 < F) : (B S F).coeff 0 = 1 := by
  rw [B, coeff_add, T_coeff S F 0 hf, U, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp [wt, heavy]

private theorem choose_bound_Z (n k : ℕ) : (Nat.choose n k : ℤ) ≤ 2^n := by
  exact_mod_cast Nat.choose_le_two_pow n k

private theorem R_coeff_bound (n k : ℕ) : |(R n).coeff k| ≤ 2^(3*n) := by
  rw [R, mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul, abs_of_nonneg
    (show (0 : ℤ) ≤ 4^n by positivity)]
  split
  · have he : (1 - X : ℤ[X]) = C (-1) * (X+C (-1)) := by
      simp only [map_neg, map_one]
      ring
    rw [he, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow,
       abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul,
       one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    calc
      _ ≤ 4^n * 2^n := mul_le_mul_of_nonneg_left (choose_bound_Z n _) (by positivity)
      _ = 2^(3*n) := by rw [show (4 : ℤ) = 2^2 by decide, ← pow_mul, ← pow_add]; ring_nf
  · rw [abs_zero, mul_zero]
    positivity

private theorem U_coeff_bound (F k : ℕ) (hf : 0 < F) :
    |(U F).coeff k| ≤ e F * 2^(3*N F) := by
  have hd : 0 < d F := by unfold d; omega
  have he : 0 ≤ e F := by unfold e; positivity
  rw [U, mul_assoc, coeff_C_mul, abs_mul, abs_of_nonneg he]
  apply mul_le_mul_of_nonneg_left _ he
  rw [coeff_X_pow_mul', coeff_expand hd]
  split_ifs
  · exact R_coeff_bound _ _
  all_goals rw [abs_zero]; positivity

theorem B_height (S : ℕ → Prop) (F k : ℕ) (hf : 0 < F) :
    |(B S F).coeff k| ≤ 5 * e F * 2^(3*N F) := by
  have ht : |(T S F).coeff k| ≤ 4 * e F * 2^(3*N F) := by
    rw [T_coeff S F k hf, abs_of_nonneg
      (mul_nonneg (wt_pos S F _).le (Int.natCast_nonneg _))]
    exact mul_le_mul (wt_upper S F _) (choose_bound_Z _ _) (Int.natCast_nonneg _)
      (by unfold e; positivity)
  rw [B, coeff_add]
  calc
    _ ≤ |(T S F).coeff k| + |(U F).coeff k| := abs_add_le _ _
    _ ≤ 4 * e F * 2^(3*N F) + e F * 2^(3*N F) := add_le_add ht (U_coeff_bound F k hf)
    _ = _ := by ring

end GateLean
