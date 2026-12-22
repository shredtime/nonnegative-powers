import GateLean.Defs

/- Entirely integral estimates. Keeping a factor M on the left eliminates
the predecessor exponent in the difference-of-powers bound. -/
namespace GateLean

private theorem light_difference (r : ℕ) (x y M D : ℤ) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ M) (hd : x - y ≤ D) :
    M * (x^r - y^r) ≤ (r : ℤ) * D * M^r := by
  have hx0 := hy.trans hyx
  have hM := hx0.trans hx
  have hD := (sub_nonneg.mpr hyx).trans hd
  induction r with
  | zero => simp
  | succ r ih =>
    have hg := mul_le_mul hd (pow_le_pow_left₀ hx0 hx r) (pow_nonneg hx0 _) hD
    have hi := mul_le_mul ih (hyx.trans hx) hy (by positivity)
    calc
      _ = M * ((x-y)*x^r) + M * (x^r-y^r) * y := by ring
      _ ≤ M * (D*M^r) + ((r : ℤ)*D*M^r)*M :=
          add_le_add (mul_le_mul_of_nonneg_left hg hM) hi
      _ = _ := by push_cast; ring

private theorem light_scalar (F r : ℕ) (hf : 0 < F) (hb : r ≤ F) :
    8 * (r : ℤ) * d F * 6^r < 6 * e F := by
  have hF : (F : ℤ) ≤ 2^F := by exact_mod_cast F.lt_two_pow_self.le
  have hr : (r : ℤ) ≤ 2^F := (Int.ofNat_le.mpr hb).trans hF
  have hd : (d F : ℤ) ≤ 10 * 2^F := by
    rw [d, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hF (by norm_num)
  have hp : (6 : ℤ)^r ≤ (2^3)^F :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 6) hb).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  calc
    _ ≤ 8 * (2 : ℤ)^F * (10 * 2^F) * (2^3)^F :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hd
        (by positivity) (by positivity)) hp (by positivity) (by positivity)
    _ = 80 * (2 : ℤ)^(5*F) := by
      rw [← pow_mul, show 5*F = F + F + 3*F by omega, pow_add, pow_add]
      ring
    _ < 2^7 * (2 : ℤ)^(5*F) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ e F := by
      rw [← pow_add, e]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ 6 * e F := by unfold e; linarith [show 0 < (2 : ℤ)^(20*F) by positivity]

theorem gap_light_bound (F r : ℕ) (hf : 0 < F) (_hr : 0 < r) (hb : r ≤ F)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 6 * e F)
    (hd : x-y ≤ (d F : ℤ)) : 8 * (x^r - y^r) < e F ^ r := by
  have he : 0 < e F := by unfold e; positivity
  have l := light_difference r x y _ _ hy hyx hx hd
  have g := light_scalar F r hf hb
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 6 * e F by positivity)
  calc
    _ = 8 * (6 * e F * (x^r - y^r)) := by ring
    _ ≤ 8 * ((r : ℤ) * d F * (6 * e F)^r) :=
      mul_le_mul_of_nonneg_left l (by norm_num)
    _ = (8 * (r : ℤ) * d F * 6^r) * e F ^ r := by rw [mul_pow]; ring
    _ < _ := mul_lt_mul_of_pos_right g (by positivity)

theorem gap_tail_bound (F r : ℕ) (hf : 0 < F) (_hr : 0 < r) (hb : r ≤ F) :
    8 * (24 * e F)^r < e F ^ r * 2^(2*r + d F) := by
  have he : 0 < e F := by unfold e; positivity
  have hp : (24 : ℤ)^r ≤ (2^5)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ = e F ^ r * (8 * (24 : ℤ)^r) := by rw [mul_pow]; ring
    _ ≤ e F ^ r * (2^3 * ((2 : ℤ)^5)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num) hp (by positivity)
        (by positivity)) (by positivity)
    _ = e F ^ r * 2^(3 + 5*r) := by rw [pow_add, pow_mul]
    _ < _ := mul_lt_mul_of_pos_left
      (pow_lt_pow_right₀ (by norm_num) (by unfold d; omega)) (by positivity)

end GateLean
