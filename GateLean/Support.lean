import GateLean.Mass

/-!
# Heavy-label support at a forbidden address

For a term using only heavy labels the total index is the length of the
word plus a sum in the semigroup with zero adjoined. The binomial block is
supported on multiples of the stride. Together these force a full carry.
-/
namespace GateLean
open Polynomial

theorem H_pow_support (S : ℕ → Prop) (F r i : ℕ) (hadd : AdditiveGate S)
    (hi : (H S F ^ r).coeff i ≠ 0) :
    ∃ u : ℕ, i = r + u ∧ (u = 0 ∨ S u) := by
  induction r generalizing i with
  | zero =>
    have : i = 0 := by
      by_contra hn
      apply hi
      simp [coeff_one, hn]
    exact ⟨0, this, Or.inl rfl⟩
  | succ r ih =>
    rw [pow_succ, coeff_mul] at hi
    by_contra h
    apply hi
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have he : a + b = i := Finset.mem_antidiagonal.mp hab
    change (H S F ^ r).coeff a * (H S F).coeff b = 0
    by_cases hx : (H S F ^ r).coeff a = 0
    · exact mul_eq_zero_of_left hx _
    by_cases hy : (H S F).coeff b = 0
    · exact mul_eq_zero_of_right _ hy
    obtain ⟨u, ha, hu⟩ := ih a hx
    exfalso
    apply h
    rcases H_supp S F b hy with h₁ | ⟨hb, _, hs⟩
    · exact ⟨u, by omega, hu⟩
    · refine ⟨u+(b-1), by omega, Or.inr ?_⟩
      rcases hu with h₀ | hu
      · rwa [h₀, zero_add]
      · exact hadd u (b-1) hu hs

theorem gap_support (S : ℕ → Prop) (F r i j : ℕ) (hadd : AdditiveGate S)
    (hf : 0 < F) (hr : 0 < r) (hb : r ≤ F) (hs : ¬ S r)
    (hi : (H S F ^ r).coeff i ≠ 0)
    (hj : (expand ℤ (d F) (P (N F) ^ r)).coeff j ≠ 0)
    (hij : i + j = address F r) : 2*r + d F ≤ i := by
  obtain ⟨u, ha, hu⟩ := H_pow_support S F r i hadd hi
  have hd : 0 < d F := by unfold d; omega
  have hj' : d F ∣ j := by
    by_contra hn
    apply hj
    rw [coeff_expand hd, ite_eq_right hn]
  obtain ⟨k, hk⟩ := hj'
  rw [ha, hk, address] at hij
  have hcarry := shifted_carry (d := d F) (k := k) (b := 3*(50*F*r)+1)
    hr (by unfold d; omega) hs hu (by omega)
  omega

end GateLean
