import GateLean.Order
import GateLean.GapScalar
import GateLean.Support
import GateLean.Pure

/-!
# Cost of the labels at a forbidden address

At a fixed product coefficient only one partner degree is possible for each
label. Evaluation at one bounds the light mass. For the heavy mass, we may
charge a factor of two for each unit of label. The support lemma pays for
a full extra carry, even when the partner is the central binomial entry.
-/

namespace GateLean
open Polynomial

private theorem ev_nonneg {p : ℤ[X]} {x : ℤ} (hp : CoeffNN p) (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg hx _)

theorem weighted_coefficient {p q : ℤ[X]} {x Z : ℤ} {l k : ℕ}
    (hp : CoeffNN p) (hx : 1 ≤ x) (hZ : 0 ≤ Z) (hq : ∀ i, q.coeff i ≤ Z)
    (hs : ∀ i j, p.coeff i ≠ 0 → q.coeff j ≠ 0 → i+j=k → l ≤ i) :
    (p*q).coeff k * x^l ≤ p.eval x * Z := by
  have hx0 : 0 ≤ x := by omega
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [Finset.sum_mul, finsetSum_coeff, Finset.sum_mul, eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  have hpos := hp i
  have hright := mul_nonneg (mul_nonneg hpos (pow_nonneg hx0 i)) hZ
  split_ifs with h
  · by_cases hi : p.coeff i = 0
    · simp [hi]
    by_cases hj : q.coeff (k-i) = 0
    · simpa only [hj, mul_zero, zero_mul] using hright
    have hi' := hs i (k-i) hi hj (Nat.add_sub_of_le h)
    calc
      _ ≤ p.coeff i * Z * x^l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq _) hpos) (pow_nonneg hx0 _)
      _ ≤ p.coeff i * Z * x^i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (mul_nonneg hpos hZ)
      _ = _ := by ring
  · simpa only [mul_zero, zero_mul] using hright

private theorem label_cost {p q : ℤ[X]} {x Z E : ℤ} {l k : ℕ}
    (hp : CoeffNN p) (hx : 1 ≤ x) (hZ : 0 < Z) (hq : ∀ i, q.coeff i ≤ Z)
    (hs : ∀ i j, p.coeff i ≠ 0 → q.coeff j ≠ 0 → i+j=k → l ≤ i)
    (hbudget : 8 * p.eval x < E * x^l) :
    8 * (p*q).coeff k < E * Z := by
  have hw := weighted_coefficient hp hx hZ.le hq hs
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (show 0 ≤ x by omega) l)
  calc
    _ = 8 * ((p*q).coeff k * x^l) := by ring
    _ ≤ 8 * (p.eval x * Z) := mul_le_mul_of_nonneg_left hw (by decide)
    _ = (8 * p.eval x) * Z := by ring
    _ < (E * x^l)*Z := mul_lt_mul_of_pos_right hbudget hZ
    _ = _ := by ring

theorem gap_reserve (S : ℕ → Prop) (F r : ℕ) (hadd : AdditiveGate S)
    (hf : 0 < F) (h1 : ¬ S 1) (hr : 0 < r) (hb : r ≤ F) (hs : ¬ S r) :
    4 * (T S F ^ r).coeff (address F r) <
    e F ^ r * (Nat.centralBinom (3*(50*F*r)) : ℤ) := by
  let Z : ℤ := Nat.centralBinom (3*(50*F*r))
  let q := expand ℤ (d F) (P (N F) ^ r)
  have hd : 0 < d F := by unfold d; omega
  have hz : 0 < Z := by unfold Z; exact_mod_cast Nat.centralBinom_pos _
  have hq (i : ℕ) : q.coeff i ≤ Z := by
    unfold q Z
    rw [coeff_expand hd]
    split
    · rw [P, ← pow_mul, coeff_one_add_X_pow, show 3*N F*r = 2*(3*(50*F*r)) by unfold N; ring]
      exact_mod_cast Nat.choose_le_centralBinom _ _
    · exact hz.le
  have hlt : CoeffNN (A S F ^ r - H S F ^ r) := by
    intro i
    rw [coeff_sub]
    exact sub_nonneg.mpr ((H_le S F).pow (H_nn S F) r i)
  have hy : 0 ≤ (H S F).eval 1 := ev_nonneg (H_nn S F) (by decide)
  have hyx : (H S F).eval 1 ≤ (A S F).eval 1 := by
    rw [← sub_nonneg, ← eval_sub]
    exact ev_nonneg (fun i => by rw [coeff_sub]; exact sub_nonneg.mpr (H_le S F i)) (by decide)
  have small := label_cost (E := e F ^ r) (x := 1) (l := 0) (k := address F r)
    hlt le_rfl hz hq (fun _ _ _ _ _ => Nat.zero_le _) (by
      rw [eval_sub, eval_pow, eval_pow, pow_zero, mul_one]
      exact gap_light_bound F r hf hr hb _ _ hy hyx (A_one S F hf h1) (AH_one S F))
  have hbig := label_cost (E := e F ^ r) (x := 2) (l := 2*r+d F) (k := address F r)
    (nn_pow (H_nn S F) r) (by decide) hz hq
    (fun i j => gap_support S F r i j hadd hf hr hb hs) (by
      rw [eval_pow]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ev_nonneg (H_nn S F) (by decide)) (H_two S F hf h1) r)
        (by decide)) (gap_tail_bound F r hf hr hb))
  rw [sub_mul, coeff_sub] at small
  rw [T, mul_pow, ← map_pow]
  change 4 * (A S F ^ r * q).coeff (address F r) < e F ^ r * Z
  omega

theorem gap_negative (S : ℕ → Prop) (F r : ℕ) (hadd : AdditiveGate S)
    (hf : 0 < F) (h1 : ¬ S 1) (hr : 0 < r) (hb : r ≤ F) (hs : ¬ S r)
    (hm : Dom (C 8 * (B S F ^ r - T S F ^ r - U F ^ r)) (T S F ^ r)) :
    (B S F ^ r).coeff (address F r) < 0 := by
  have hd : 0 < d F := by unfold d; omega
  have hu : 2 * (U F ^ r).coeff (address F r) ≤
      -(e F ^ r * (Nat.centralBinom (3*(50*F*r)) : ℤ)) := by
    rw [U, mul_pow, mul_pow, ← C_pow, ← pow_mul, ← map_pow, mul_assoc,
        coeff_C_mul, address, Nat.add_comm, coeff_X_pow_mul, coeff_expand_mul' hd]
    rw [mul_left_comm, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (pure_neg F r hf hr) (by unfold e; positivity)
  have hg := gap_reserve S F r hadd hf h1 hr hb hs
  have hm' := hm (address F r)
  rw [coeff_C_mul, coeff_sub, coeff_sub, abs_le] at hm'
  omega

end GateLean
