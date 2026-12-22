import Critical.CubeTail

/-! Uniform absorption at every radius between exp(-3n) and one.
The volume factors cost at most exp(22n) after the rescaling. -/
noncomputable section
namespace Critical.Cube
open Filter
set_option maxHeartbeats 550000

private theorem absorb (C K : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w →
      C*Real.exp (-(n^2)/3200)*(w^2)⁻¹*((w^2/n^2)^2)⁻¹ ≤ Real.exp (-K*n) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3200*(22+K+C))] with n hn hN
  intro w hw
  have hn' := zero_lt_one.trans_le hn
  have hw' := (Real.exp_pos _).trans_le hw
  have hi : w⁻¹ ≤ Real.exp (3*n) := by
    refine (inv_anti₀ (Real.exp_pos _) hw).trans_eq ?_
    rw [neg_mul,Real.exp_neg,inv_inv]
  have h₀ : n ≤ Real.exp n := by linarith only [Real.add_one_le_exp n]
  have h₁ : C ≤ Real.exp C := by linarith only [Real.add_one_le_exp C]
  have h₂ : (w^2)⁻¹*((w^2/n^2)^2)⁻¹ ≤ Real.exp (22*n) := by
    calc
      _ = n^4*(w⁻¹)^6 := by field_simp; ring
      _ ≤ (Real.exp n)^4 * (Real.exp (3*n))^6 :=
        mul_le_mul (pow_le_pow_left₀ hn'.le h₀ 4)
          (pow_le_pow_left₀ (inv_nonneg.mpr hw'.le) hi 6) (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
        push_cast
        ring_nf
  rw [mul_assoc (C*_) _ _]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) h₂
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hN hn'.le,mul_le_mul_of_nonneg_left hn hc]

private theorem decay (n : ℝ) :
    Real.exp (-(n^2)) ≤ Real.exp (-(n^2)/3200)^2 := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [sq_nonneg n]

private theorem cost (n σ B H : ℝ) (hB : 0 ≤ B) :
    2*(256*1^2*Real.exp (-(n^2))*(B/σ^2)) +
    2*((4*Real.exp (-(n^2)/3200))^2*(H/(2*σ)^2)) ≤
      (512*B+8*H)*Real.exp (-(n^2)/3200)^2*(σ^2)⁻¹ := by
  calc
    _ ≤ 2*(256*1^2*Real.exp (-(n^2)/3200)^2*(B/σ^2)) +
        2*((4*Real.exp (-(n^2)/3200))^2*(H/(2*σ)^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (decay n) (by norm_num)) (by positivity))
        (by norm_num)) le_rfl
    _ = _ := by
      rw [mul_pow (2:ℝ) σ,div_eq_mul_inv H,mul_inv_rev]
      ring

theorem margin (B H M K : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      let σ := w^2/n^2
      let D := 2*(256*1^2*Real.exp (-(n^2))*(B/σ^2)) +
        2*((4*Real.exp (-(n^2)/3200))^2*(H/(2*σ)^2))
      let a := Real.exp (-(n^2)/6400)
      (M/w^2)*((a^2*(H/σ^2) + a⁻¹^2*D)/2) ≤ Real.exp (-K*n) := by
  filter_upwards [absorb (M*(512*B+9*H)/2) K (by positivity)] with n hn
  intro w hw _
  let σ := w^2/n^2
  let E := Real.exp (-(n^2)/3200)
  let a := Real.exp (-(n^2)/6400)
  have he : a^2 = E := by
    unfold a E
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hp : 0 < E := Real.exp_pos _
  have hx : a⁻¹^2 * ((512*B+8*H)*E^2*(σ^2)⁻¹) = (512*B+8*H)*E*(σ^2)⁻¹ := by
    rw [inv_pow,he]
    calc
      _ = (E⁻¹*E)*((512*B+8*H)*E*(σ^2)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp.ne',one_mul]
  dsimp only
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cost n σ B H hB) (sq_nonneg a⁻¹)))
    (by norm_num)) (by positivity)) ?_
  apply le_trans _ (hn w hw)
  change (M/w^2)*((a^2*(H/σ^2) + a⁻¹^2*((512*B+8*H)*E^2*(σ^2)⁻¹))/2) ≤
    M*(512*B+9*H)/2*E*(w^2)⁻¹*(σ^2)⁻¹
  rw [hx,he]
  exact le_of_eq (by ring)

theorem degree_bound_eventually (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, (⌈(2*(C*n^5)+n^2)/Real.log 2⌉₊:ℝ)^4 ≤ n^24 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*C+1)/Real.log 2+1)] with n hn hN
  have hn' := zero_lt_one.trans_le hn
  have he : (⌈(2*(C*n^5)+n^2)/Real.log 2⌉₊:ℝ) ≤ n^6 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    calc
      _ ≤ (2*(C*n^5)+n^5)/Real.log 2+n^5 :=
        add_le_add (div_le_div_of_nonneg_right
          (add_le_add le_rfl (pow_le_pow_right₀ hn (by decide : 2 ≤ 5))) h₂.le) (one_le_pow₀ hn)
      _ = ((2*C+1)/Real.log 2+1)*n^5 := by ring
      _ ≤ n*n^5 := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_left₀ (by positivity) he 4).trans_eq (by ring)

private theorem discard (B K : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      B*Real.exp (-(n^2)/3200)^2*((w^2/n^2)^2)⁻¹ ≤ Real.exp (-K*n) := by
  filter_upwards [absorb B K hB] with n hn
  intro w hw hw'
  have hp := (Real.exp_pos _).trans_le hw
  have he : Real.exp (-(n^2)/3200) ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith only [sq_nonneg n])
  have hi : 1 ≤ (w^2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hp)).mpr (pow_le_one₀ hp.le hw')
  apply le_trans _ (hn w hw)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (show Real.exp (-(n^2)/3200)^2 ≤ _ by rw [sq]; exact mul_le_of_le_one_right (Real.exp_pos _).le he) hB).trans
    (le_mul_of_one_le_right (by positivity) hi)) (by positivity)

theorem margin_hs (B H K : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      let σ := w^2/n^2
      let D := 2*(256*1^2*Real.exp (-(n^2))*(B/σ^2)) +
        2*((4*Real.exp (-(n^2)/3200))^2*(H/(2*σ)^2))
      D ≤ Real.exp (-K*n) := by
  filter_upwards [discard (512*B+8*H) K (by positivity)] with n hn
  exact fun w hw hw' => (cost n _ B H hB).trans (hn w hw hw')

theorem margin_corr (B K : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      256*4^2*Real.exp (-(n^2))*(B/(w^2/4)^2) ≤ Real.exp (-K*n) := by
  filter_upwards [discard (65536*B) K (by positivity),eventually_ge_atTop (1:ℝ)] with n hn hn'
  intro w hw hw'
  have hp := (Real.exp_pos _).trans_le hw
  have hn'' := zero_lt_one.trans_le hn'
  calc
    _ ≤ 256*4^2*Real.exp (-(n^2)/3200)^2*(B/(w^2/4)^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay n) (by norm_num))
        (by positivity)
    _ = 65536*B*Real.exp (-(n^2)/3200)^2*((w^2)^2)⁻¹ := by field_simp; ring
    _ ≤ 65536*B*Real.exp (-(n^2)/3200)^2*((w^2/n^2)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (div_le_self (sq_nonneg w) (one_le_pow₀ hn')) 2)
    _ ≤ _ := hn w hw hw'

end Critical.Cube

