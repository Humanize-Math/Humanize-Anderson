import Critical.AlarmMaskKernelRate
import Critical.AlarmColumnDecay

/-! Integrating the heat-kernel exponential against a localized test
costs four powers of its microscopic scale, and L² costs two more. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance exteriorRadialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance exteriorRadialProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 920000


variable {D w r A γ M t C : ℝ} {x y z : UnitTorus}

theorem radial_shift (γ w : ℝ) (x y : UnitTorus) :
    radial γ w (y-x) = Real.exp (-γ*(dist x y/w)) := by
  rw [radial,dist_zero_right,← dist_eq_norm,dist_comm,neg_mul]

theorem SpatialCost.shift {D : ℝ} (h : SpatialCost γ D) (hw : 0 < w) (x : UnitTorus) :
    (∫ y : UnitTorus, radial γ w (y-x)) ≤ D*w^4 := by
  rw [integral_sub_right_eq_self]
  exact h.integral w hw

theorem radial_split (hw : 0 < w) (hg : 0 < γ)
    (hx : (2*A+1)*r ≤ dist x z) (hy : dist y z ≤ A*r) :
    Real.exp (-γ*(dist x y/w)) ≤
      Real.exp (-(γ/4)*(r/w)) * radial (γ/4) w (x-z) * radial (γ/4) w (y-x) := by
  rw [radial_shift,radial_shift,dist_comm z x,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h : r + dist x z + dist x y ≤ 4 * dist x y := by
    linarith only [hx,hy,dist_triangle x y z,dist_nonneg (x := x) (y := y)]
  have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hw.le) hg.le
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem exterior_sample (hw : 0 < w) (hg : 0 < γ) (hd : SpatialCost (γ/4) D)
    (ht : 0 < t) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hx : (2*A+1)*r ≤ dist x z) (K : UnitTorus → ℂ) (u : UnitTorusL2)
    (hK : ∀ y, ‖K y‖ ≤ C/w^6 * Real.exp (-γ*(dist x y/w)))
    (hu : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖u y‖ ≤ t⁻¹*M ∧ (A*r < dist y z → u y = 0)) :
    t*‖∫ y, K y * u y‖ ≤
      C*M*D/w^2 * Real.exp (-(γ/4)*(r/w)) * radial (γ/4) w (x-z) := by
  have hp := radial_pos (γ/4) w (x-z)
  let d := C/w^6 * (Real.exp (-(γ/4)*(r/w)) * radial (γ/4) w (x-z)) * (t⁻¹*M)
  have he : 0 ≤ d := by unfold d; positivity
  have h₀ : Integrable (fun y : UnitTorus => radial (γ/4) w (y-x)) volume :=
    ((radial_cont _ _).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖K y * u y‖ ≤ d*radial (γ/4) w (y-x) := by
    filter_upwards [hu] with y hy
    rcases lt_or_ge (A*r) (dist y z) with h|h
    · rw [hy.2 h,mul_zero,norm_zero]
      exact mul_nonneg he (radial_pos _ _ _).le
    rw [norm_mul]
    refine (mul_le_mul ((hK y).trans
      (mul_le_mul_of_nonneg_left (radial_split hw hg hx h) (by positivity))) hy.1
      (norm_nonneg _) ((norm_nonneg _).trans ((hK y).trans
        (mul_le_mul_of_nonneg_left (radial_split hw hg hx h) (by positivity))))).trans_eq ?_
    unfold d
    ring
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (h₀.const_mul d) h₁) ht.le).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd.shift hw x) he) ht.le).trans_eq ?_
  unfold d
  field_simp
  ring

theorem exterior_l2 {E : ℝ} (he : 0 ≤ E) (hw : 0 < w) (hd : SpatialCost γ D)
    (f : UnitTorusL2) (hf : ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖f y‖ ≤ E/w^2 * radial γ w (y-z)) : ‖f‖ ≤ E*Real.sqrt D := by
  have hh := hd.bound
  have hγ := hd.positive
  have ha : Integrable (fun y : UnitTorus => radial γ w (y-z)) volume :=
    ((radial_cont _ _).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner f f)]
  refine (integral_mono_ae (L2.integrable_inner f f).re (ha.const_mul ((E/w^2)^2)) ?_).trans ?_
  · filter_upwards [hf] with y hy
    rw [← norm_sq_eq_re_inner]
    refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
    rw [mul_pow,sq (radial _ _ _)]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (radial_pos _ _ _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))) (sq_nonneg _)
    exact mul_nonneg hγ.le (div_nonneg dist_nonneg hw.le)
  · rw [integral_const_mul,mul_pow,Real.sq_sqrt hh]
    refine (mul_le_mul_of_nonneg_left (hd.shift hw z) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

end Critical.Shield.Alarm.Mass
