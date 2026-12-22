import Critical.JointCellBoot
import Critical.TangentQuarticPrice
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance moderateScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

private theorem scale_weight {b z C D A k N : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hz : 0 < z) (hc : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hd : D ≤ A*logMass b z) (r : ℕ) :
    (1+|Real.log z|)^r * nonlinearIncrementThreshold C k N z b * D^2 ≤
      (C*A^2*z)*((k/Real.sqrt N)*logMass b z^(r+6) +
        2*z*(b^2*logMass b z^(r+6))) := by
  let U := logMass b z
  have hp : 1 ≤ U := logMass_large b z
  have hp' := zero_le_one.trans hp
  have ht : 1+|Real.log z| ≤ U := by unfold U logMass; linarith only [abs_nonneg (Real.log b)]
  have he : z^2*b^3 ≤ U^4*(z^2*b^2) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hu (by decide)) (sq_nonneg _)
  unfold nonlinearIncrementThreshold
  change _ * (C * (U^4 * _ + _)) * _ ≤ _
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) ht r)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc) (by positivity) (by positivity))
      (pow_le_pow_left₀ hD hd 2) (by positivity) (by positivity)).trans_eq ?_
  unfold U
  rw [pow_add]
  ring

/-- Cells retain a factor of the rough threshold in each of two factors.
This gives a strict power saving even at the lower end of that estimate. -/
theorem small_scale {C f A : ℝ} (hc : 0 ≤ C) (hf : 0 < f) (k r : ℕ) :
    ∀ᶠ N in atTop, ∀ {b D : ℝ}, 0 < b → b ≤ 1 → |Real.log b| ≤ 20*Real.log N →
      0 ≤ D → D ≤ A*logMass b (roughThreshold f N 4) →
      (1+|Real.log (roughThreshold f N 4)|)^r *
        nonlinearIncrementThreshold C ((1+Real.log N)^k) N (roughThreshold f N 4) b *
        D^2 ≤ N^(-3/4:ℝ)/16 := by
  let p := r+6
  let T := 22+|Real.log f|
  have ht : 0 ≤ T := by unfold T; positivity
  let G := 16*C*A^2*(f+2*f^2)*T^p
  have hh := (tendsto_coarse_logPower_mul_rpow (k+p+8)
      (by norm_num : (1:ℝ)/4 ≤ 1/4)).const_mul G
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ) < 1),
    (tendsto_roughThreshold_atTop_zero f 4).eventually_le_const zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with N hm hs hn
  intro b D hb hu hl hD hd
  let z := roughThreshold f N 4
  let X := 1+Real.log N
  have h := zero_lt_one.trans_le hn
  have hz : 0 < z := threshold hf hn
  have hX : 1 ≤ X := le_add_of_nonneg_right (Real.log_nonneg hn)
  have hX' := zero_lt_one.trans_le hX
  have hw : logMass b z ^ p ≤ (T*X)^p :=
    pow_le_pow_left₀ (zero_le_one.trans (logMass_large b z))
      (logMass_upper hf hn le_rfl hs hl) p
  have hw' : b^2 * logMass b z^p ≤ (T*X)^p :=
    (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans (logMass_large b z)) p)
      (pow_le_one₀ hb.le hu)).trans hw
  refine (scale_weight hb hu hz hc hD (pow_nonneg hX'.le k) hd r).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ X^k/Real.sqrt N))
    (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2*z))) (by positivity :
      0 ≤ C*A^2*z)).trans ?_
  have hζ : z = f*X^4/Real.sqrt N := by
    unfold z X roughThreshold
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg h.le,← Real.sqrt_eq_rpow]
    ring
  have hx : X^(k+p+4) ≤ X^(k+p+8) := pow_le_pow_right₀ hX (by omega)
  have hy : X^(p+8) ≤ X^(k+p+8) := pow_le_pow_right₀ hX (by omega)
  have hgon : G*X^(k+p+8)/N ≤ N^(-3/4:ℝ) := by
    change G*(X^(k+p+8)*N^(-(1/4):ℝ)) ≤ 1 at hm
    have hu := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg h.le (-3/4))
    rw [one_mul,mul_assoc G,mul_assoc (X^(k+p+8)),← Real.rpow_add h,
      show (-(1/4:ℝ))+ -3/4 = -1 by norm_num,Real.rpow_neg_one] at hu
    simpa only [div_eq_mul_inv,mul_assoc] using hu
  rw [hζ]
  calc
    _ = C*A^2*T^p*(f*X^(k+p+4) + 2*f^2*X^(p+8))/N := by
      rw [mul_pow,pow_add,pow_add,pow_add]
      have hN := Real.sqrt_pos_of_pos h
      conv_rhs => rhs; rw [← Real.sq_sqrt h.le]
      field_simp
      ring
    _ ≤ C*A^2*T^p*(f*X^(k+p+8) + 2*f^2*X^(k+p+8))/N := by gcongr
    _ = G*X^(k+p+8)/N/16 := by unfold G; ring
    _ ≤ _ := div_le_div_of_nonneg_right hgon (by norm_num)

end PointCut
end Critical.Shield.Method
