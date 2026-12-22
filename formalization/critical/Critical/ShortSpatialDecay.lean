import Critical.ShortFeatureTests

/-! Scale-uniform mass of a polynomial weight on the four-torus.
The integral at width w is bounded by the mass of one ball and
one thirty-second of the integral at width 2w. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w)
open Metric
local notation "τ" => (volume : Measure UnitTorus)

def decay (w : ℝ) (n : ℕ) (u x : UnitTorus) := 1 / (1 + dist x u / w)^n

include hw
theorem decay_pos (n : ℕ) (u x : UnitTorus) : 0 < decay w n u x := by
  unfold decay
  positivity

theorem decay_le_one (n : ℕ) (u x : UnitTorus) : decay w n u x ≤ 1 := by
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by exact le_add_of_nonneg_right (by positivity : 0 ≤ dist x u / w)) (n := n))
    |>.trans_eq (one_div_one)

theorem decay_cont (n : ℕ) (u : UnitTorus) : Continuous (decay w n u) :=
  continuous_const.div ((continuous_const.add
    ((continuous_id.dist continuous_const).div_const w)).pow n) fun _ => by positivity

theorem decay_int (n : ℕ) (u : UnitTorus) : Integrable (decay w n u) τ :=
  (decay_cont hw n u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit hw in
private theorem shrink {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 16 ≤ n) :
    1 / (1+r)^n ≤ (1/32) * (1 / (1+r/2)^n) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hv : 32 ≤ (4/3:ℝ)^n :=
    (by norm_num : (32:ℝ) ≤ (4/3:ℝ)^16).trans (pow_le_pow_right₀ (by norm_num) hn)
  have he : 32*(1+r/2)^n ≤ (1+r)^n := calc
    _ ≤ (4/3:ℝ)^n*(1+r/2)^n := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = ((4/3:ℝ)*(1+r/2))^n := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) he

private theorem decay_step {n : ℕ} (hn : 16 ≤ n) (u : UnitTorus) :
    (∫ x, decay w n u x) ≤ (2*w)^4 + (1/32)*(∫ x, decay (2*w) n u x) := by
  have hw' : 0 < 2*w := by positivity
  have hi := decay_int hw n u
  have hj := decay_int hw' n u
  rw [← integral_add_compl (s := ball u w) measurableSet_ball hi]
  refine add_le_add ?_ ?_
  · have hh := integral_mono (hi.integrableOn (s := ball u w)) (integrable_const 1)
      (decay_le_one hw n u)
    rw [setIntegral_const,smul_eq_mul,mul_one] at hh
    exact hh.trans (Seed.ball_upper u hw)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (integral_mono_measure
      (Measure.restrict_le_self (s := (ball u w)ᶜ))
      (.of_forall fun x => (decay_pos hw' n u x).le) hj) (by norm_num : (0:ℝ) ≤ 1/32))
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn (hj.integrableOn.const_mul _)
      measurableSet_ball.compl ?_
    intro x hx
    have hr : 1 ≤ dist x u / w := (one_le_div hw).mpr (le_of_not_gt hx)
    unfold decay
    rw [mul_comm (2:ℝ) w,← div_div]
    exact shrink hr hn

theorem decay_mass {n : ℕ} (hn : 16 ≤ n) (u : UnitTorus) :
    (∫ x, decay w n u x) ≤ 32*w^4 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/w) (by norm_num : (1:ℝ) < 2)
  have h : 1 ≤ (2:ℝ)^k*w := ((div_lt_iff₀ hw).mp hk).le
  clear hk
  induction k generalizing w with
  | zero =>
    simp only [pow_zero,one_mul] at h
    have hh := integral_mono (decay_int hw n u) (integrable_const 1) (decay_le_one hw n u)
    rw [integral_const,measureReal_univ_eq_one,one_smul] at hh
    exact hh.trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h))
  | succ k ih =>
    rw [pow_succ,mul_assoc] at h
    exact (decay_step hw hn u).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (ih (by positivity) h) (by norm_num : (0:ℝ) ≤ 1/32))).trans_eq
        (by ring))

end Critical.ShortTest.ShortAt
