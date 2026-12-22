import GateLean.MixSum
import GateLean.Cancel
import GateLean.Pure
import GateLean.Weights

/- One paired cancellation per mixed product, retaining the label reserve
   and all the binomial multiplicities from the power of the sum. -/
namespace GateLean
open Polynomial

/-- One ordered label word supplies at least the indicated monomial.
We may discard a factor two from each base label. -/
private theorem mix_word (S : ℕ → Prop) (F j : ℕ) (hf : 0 < F)
    (hb : j+1 ≤ 2*F+1) :
    Dom (C ((2 * e F)^j) * X^(2*(j+1))) (A S F ^ (j+1)) := by
  have he : 0 < e F := by unfold e; positivity
  intro k
  rw [coeff_C_mul_X_pow]
  split
  · rename_i hk
    subst k
    rw [abs_of_nonneg (by positivity : 0 ≤ (2 * e F)^j)]
    apply (pow_le_pow_left₀ (by positivity) (show 2 * e F ≤ 4 * e F by omega) j).trans
    simpa only [Nat.add_sub_cancel] using A_word S F (j+1) hf (Nat.succ_pos _) hb
  · rw [abs_zero]
    exact nn_pow (A_nn S F) _ _

/-- The factor 2^j supplied by the label word pays for the j unpaired
signed blocks. Only the single paired block pays a factor e. -/
private theorem mix_pair {a p q : ℤ[X]} (j l r n : ℕ) {z : ℤ}
    (he : 0 < z) (ha : CoeffNN a) (hp : CoeffNN p)
    (hw : Dom (C ((2*z)^j) * X^(2*(j+1))) (a^(j+1)))
    (hc : Dom (C (3^n) * (p*q)) (C (2^n) * p^2))
    (hq : Dom q (C 2 * p))
    (hh : ((2:ℤ)^r * 8) * (2^n * z) ≤ 3^n) :
    Dom (C ((2:ℤ)^r * 8) *
      ((C z * X^2 * q)^(j+1) * (a*p)^(l+1))) ((a*p)^((j+1)+(l+1))) := by
  have ht := (ha.dom.pow (l+1)).mul (hp.dom.pow l)
  have h := ((nn_C he.le).dom.mul hw).mul ((hc.mul (hq.pow j)).mul ht)
  refine mix_clear (w := (2:ℤ)^j) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_ hh
  convert h using 1 <;> simp only [map_mul, map_pow, map_ofNat] <;> ring


private theorem mix_assembled {a p q : ℤ[X]} (r n : ℕ) {z : ℤ}
    (he : 0 < z) (ha : CoeffNN a) (hp : CoeffNN p)
    (hw : ∀ j, j+1 ≤ r → Dom (C ((2*z)^j) * X^(2*(j+1))) (a^(j+1)))
    (hc : Dom (C (3^n) * (p*q)) (C (2^n) * p^2))
    (hq : Dom q (C 2 * p))
    (hh : ((2:ℤ)^r * 8) * (2^n * z) ≤ 3^n) (hr : 0 < r) :
    Dom (C 8 * ((a*p + C z * X^2 * q)^r - (a*p)^r - (C z * X^2 * q)^r))
      ((a*p)^r) := by
  refine mix_sum (a*p) (C z * X^2 * q) r hr (coeffNN_mul ha hp) ?_
  intro j hj hjr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have H := mix_pair j (r-(j+1)-1) r n he ha hp (hw j hjr.le) hc hq hh
  rw [show r-(j+1)-1+1 = r-(j+1) by omega, Nat.add_sub_of_le hjr.le] at H
  exact H

theorem mixed_dom (S : ℕ → Prop) (F r : ℕ) (hf : 0 < F)
    (hr : 0 < r) (hb : r ≤ 2*F+1) :
    Dom (C 8 * (B S F ^ r - T S F ^ r - U F ^ r)) (T S F ^ r) := by
  have he : 0 < e F := by unfold e; positivity
  have hn : 0 < N F := by unfold N; omega
  have hd : 0 < d F := by unfold d; omega
  have heven : 2 ∣ N F := by unfold N; omega
  have hp := ((P_nn (N F)).dom.expand hd).nn
  have hc := (cancel_dom (N F)).expand hd
  simp only [map_mul (expand ℤ (d F)), map_pow (expand ℤ (d F)), expand_C] at hc
  have hq := (pure_dom (N F) 1 hn heven (by decide)).expand hd
  simp only [pow_one, map_mul (expand ℤ (d F)), expand_C] at hq
  unfold B T U
  exact mix_assembled r (N F) he (A_nn S F) hp
    (fun j hj => mix_word S F j hf (hj.trans hb)) hc hq (mix_scalar F r hf hb) hr

end GateLean
