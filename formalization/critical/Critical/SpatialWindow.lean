import Critical.SpatialSteps
import Critical.ContactBridgePair

/-! Conversion between continuous exponential envelopes, weighted
L² norms, and mass in balls on the four-dimensional unit torus. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact Decay
variable {κ a T K γ : ℝ} {F : UnitTorus → ℂ}

def W (x : UnitTorus) (s κ : ℝ) (u : UnitTorusL2) := ‖Decay.weight (radial x s κ) u‖

theorem W_nn (x : UnitTorus) (s κ : ℝ) (u : UnitTorusL2) : 0 ≤ W x s κ u :=
  norm_nonneg _

theorem W_add (x : UnitTorus) (s κ : ℝ) (u v : UnitTorusL2) :
    W x s κ (u+v) ≤ W x s κ u + W x s κ v := by
  rw [W,map_add]
  exact norm_add_le _ _

theorem W_rms (hs : 0 < s) (hu : s ≤ 1) (hk : 0 ≤ κ)
    (h : ∀ x, W x s κ u ≤ s^2*T) :
    RMS u s ((Real.exp (κ*(1+2*Real.pi))*T)^2) := by
  intro x
  let v := Decay.weight (radial x s κ) u
  let D := Real.exp (κ*(1+2*Real.pi))
  have hi : Integrable (fun y => ‖v y‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  have he : MeasurableSet (Metric.ball x s) := measurableSet_ball
  rw [← integral_indicator he]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) y) (hi.const_mul (D^2)) ?_).trans ?_
  · filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) u]
      with y hy
    by_cases hz : y ∈ Metric.ball x s
    · rw [Set.indicator_of_mem hz,← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold v Decay.weight
      rw [hy,norm_mul]
      change ‖u y‖ ≤ D * (‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖u y‖)
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      unfold D
      rw [← Real.exp_add,Real.one_le_exp_iff,← sub_eq_add_neg,sub_nonneg]
      refine (screeningDistanceWeight_bounds x y hs hu hk).2.trans ?_
      have hl := Metric.mem_ball.mp hz
      refine (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hl.le (by positivity : 0 ≤ 2*Real.pi)) s)
        (by positivity : 0 ≤ κ/s)).trans_eq ?_
      field_simp
      ring
    · rw [Set.indicator_of_not_mem hz]
      positivity
  · rw [integral_const_mul,complexL2_integral_norm_sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) (h x) 2)
      (sq_nonneg D)).trans_eq (by unfold D; ring)

theorem weighted_integral (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s K : ℝ}, 0 < s → 0 ≤ K → ∀ x : UnitTorus, ∀ u : UnitTorusL2,
      (∀ᵐ y ∂ν, ‖u y‖ ≤ K*Real.exp (-γ*(dist x y/s))) → ‖u‖ ≤ B*s^2*K := by
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le (by positivity : 0 < 2*γ)
  refine ⟨Real.sqrt D,by positivity,?_⟩
  intro s K hs hK x u h
  let f (z : UnitTorus) := Real.exp (-(2*γ*(dist x z/s)))
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, f z) ≤ D*s^4 := by
    rw [← integral_add_left_eq_self (μ := ν) f x]
    have hx (z : UnitTorus) : dist x (x+z) = dist z 0 := by
      rw [dist_comm]; simpa only [add_zero] using dist_add_left x z 0
    simpa only [f,hx] using hd hs
  have hj : Integrable (fun z => ‖u z‖^2) ν := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp u).1).mp (Lp.memLp u)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← complexL2_integral_norm_sq]
  refine (integral_mono_ae hj (hi.const_mul (K^2)) ?_).trans ?_
  · filter_upwards [h] with z hz
    refine (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq ?_
    unfold f
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    congr 2
    ring
  · rw [integral_const_mul,mul_pow,mul_pow,Real.sq_sqrt hD]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

theorem W_window (hk : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s a K : ℝ}, 0 < s → s ≤ 1 → a*s ≤ κ/3 → 0 ≤ K →
      ∀ x : UnitTorus, ∀ u : UnitTorusL2,
      (∀ᵐ y ∂ν, window a x y * ‖u y‖ ≤ K) → W x s κ u ≤ B*s^2*K := by
  obtain ⟨B,hB,h⟩ := weighted_integral (by positivity : 0 < κ/3)
  refine ⟨B,hB,?_⟩
  intro s a K hs hu ha hK x u he
  refine h hs hK x _ ?_
  filter_upwards [he,torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) u]
    with y hy hz
  rw [Decay.weight,hz,norm_mul]
  change ‖(Real.exp (-screeningDistanceWeight x s κ y):ℂ)‖ * ‖u y‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le)
  rw [window,mul_right_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hb := (screeningDistanceWeight_bounds x y hs hu hk.le).1
  rw [dist_comm y x] at hb
  refine (neg_le_neg hb).trans ?_
  field_simp
  rw [mul_comm s 3,div_le_div_iff_of_pos_right (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right ha (dist_nonneg : 0 ≤ dist x y)]

end Critical.Shield.Spatial
