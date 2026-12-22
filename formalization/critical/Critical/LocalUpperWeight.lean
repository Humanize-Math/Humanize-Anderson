import Critical.MaskProbeScores
import Critical.MaskBank
import Critical.DecayWeight
import FixedMass.RareMarkedWeightedHeat
import FixedMass.MicroscopicNoiseLocality

/-! Uniform exponential tails for the actual heat-smoothed probes.
The estimate is valid for both Euclidean and torus normalization. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open scoped Topology
namespace Pulse
variable (v : Pulse) {w b : ℝ}

private def majorWeight (w b : ℝ) : C(UnitTorus,ℝ) :=
  ⟨fun z => b/w*(w+2*Real.pi*dist z 0),by fun_prop⟩

private theorem major_slope (hw : 0 < w) (hb : 0 < b) (x y : UnitTorus) :
    majorWeight w b x - majorWeight w b y ≤ (2*Real.pi*b)*(dist x y/w) := by
  simp only [majorWeight,ContinuousMap.coe_mk]
  rw [← mul_sub,add_sub_add_left_eq_sub,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith only [dist_triangle x y 0] : dist x 0 - dist y 0 ≤ dist x y)
      (by positivity : 0 ≤ 2*Real.pi)) (by positivity : 0 ≤ b/w)).trans_eq ?_
  ring

private theorem translated_weight (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 < b)
    (y : UnitTorus) (f : UnitTorusL2) :
    ‖Decay.weight (screeningDistanceWeight y w b) (torusTranslationIsometry y f)‖ ≤
      ‖Decay.weight (majorWeight w b) f‖ := by
  have hm : MeasurePreserving (fun z : UnitTorus => z-y) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-y))
  let g := Decay.weight (majorWeight w b) f
  change _ ≤ ‖g‖
  rw [← (torusTranslationIsometry y).norm_map g,← one_mul ‖torusTranslationIsometry y g‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight
      (screeningDistanceWeight y w b)) (torusTranslationIsometry y f),
    torusTranslationIsometry_coe y f,torusTranslationIsometry_coe y g,
    hm.quasiMeasurePreserving.ae (torusMultiplication_coe
      (unitTorusExponentialWeight (majorWeight w b)) f)] with z hz hf hg hh
  change g (z-y) = _ at hh
  rw [Decay.weight,hz,hf,hg,hh,one_mul,norm_mul,norm_mul]
  change ‖(Real.exp (screeningDistanceWeight y w b z):ℂ)‖ * ‖f (z-y)‖ ≤
    ‖(Real.exp (majorWeight w b (z-y)):ℂ)‖ * ‖f (z-y)‖
  rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [majorWeight,ContinuousMap.coe_mk,
    show dist (z-y) 0 = dist z y by simpa only [sub_self] using dist_sub_right z y y]
  exact (screeningDistanceWeight_bounds y z hw h₁ hb.le).2

theorem supported_periodized (hw : 0 < w) :
    ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ Metric.closedBall 0 (w*v.δ) → v.periodized hw z = 0 := by
  filter_upwards [v.periodized_coe hw] with x hx h
  have hh := lt_of_not_ge (fun he => h (Metric.mem_closedBall.mpr he))
  have hs (k : Grid 4) : v.scaled w (torusRepresentative4 1 x + gridPoint 1 k) = 0 := by
    let z := torusRepresentative4 1 x + gridPoint 1 k
    have hz : torusProjection4 1 z = x := by
      unfold z
      rw [torusProjection4_add_grid,torusProjection4_representative]
    apply v.scaled_support hw
    refine hh.trans_le ?_
    change dist x 0 ≤ ‖z‖
    rw [← hz,dist_zero_right,pi_norm_le_iff_of_nonempty]
    intro i
    exact (QuotientAddGroup.norm_mk_le_norm :
      ‖(z i : AddCircle (1:ℝ))‖ ≤ ‖z i‖).trans (norm_le_pi_norm z i)
  rw [hx]
  change ((∑' k : Grid 4, (v.scaled w (torusRepresentative4 1 x + gridPoint 1 k) : ℂ)).re : ℂ) = 0
  simp [hs]

def tailConst (b : ℝ) :=
  (4*Real.exp (2*v.γ*(2*Real.pi*b)^2))*(Real.exp (b*(1+2*Real.pi*v.δ))*‖v.plane 0‖)

theorem weighted_raw (hw : 0 < w) (hb : 0 < b) (hs : w*v.δ < 1/2) :
    ‖Decay.weight (majorWeight w b) (v.raw w)‖ ≤ v.tailConst b := by
  have hh (x : UnitTorus) (hx : x ∈ Metric.closedBall 0 (w*v.δ)) :
      majorWeight w b x ≤ b*(1+2*Real.pi*v.δ) := by
    change b/w*(w+2*Real.pi*dist x 0) ≤ _
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Metric.mem_closedBall.mp hx) (by positivity : 0 ≤ 2*Real.pi)))
      (by positivity : 0 ≤ b/w)).trans_eq ?_
    field_simp
    ring
  have he := norm_exponentialWeight_source_le (majorWeight w b) hh
    (v.periodized hw) (v.supported_periodized hw)
  have hnorm := v.moved_norm hw hs 0
  rw [moved,LinearIsometryEquiv.norm_map] at hnorm
  rw [hnorm] at he
  have hi := norm_terminalSmoothing_exponential_weight_le v.time hw (majorWeight w b)
    (major_slope hw hb) (v.periodized hw)
  dsimp only at hi
  rw [terminalSmoothing_eq_torusFourierHeat] at hi
  rw [raw,dif_pos hw]
  exact hi.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem weighted_fixed (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 < b) (hs : w*v.δ < 1/2)
    (y : UnitTorus) :
    ‖Decay.weight (screeningDistanceWeight y w b) (v.fixed w y)‖ ≤
      ‖v.euclidean v.γ‖⁻¹*v.tailConst b := by
  refine (translated_weight hw h₁ hb y (((‖v.euclidean v.γ‖⁻¹ : ℝ) : ℂ) • v.raw w)).trans ?_
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (v.weighted_raw hw hb hs) (by positivity)

theorem weighted_probe (hb : 0 < b) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ y : UnitTorus,
      ‖Decay.weight (screeningDistanceWeight y w b) (v.probe w y)‖ ≤
        (‖v.euclidean v.γ‖/2)⁻¹*v.tailConst b := by
  have ht := v.euclidean_pos v.time.le
  have hh := (v.norm_limit v.γ).eventually (lt_mem_nhds (half_lt_self ht))
  have small : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,small,scale_small v.δ,hh] with w hw h₁ hs he y
  have he' : ‖v.euclidean v.γ‖/2 ≤ ‖v.raw w‖ := by
    rw [← v.torus_raw]
    exact le_of_lt he
  refine (translated_weight hw h₁.le hb y (v.normalized w)).trans ?_
  rw [normalized,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (half_pos ht) he')
    (v.weighted_raw hw hb hs) (norm_nonneg _) (by positivity)

end Pulse
end Critical.Shield
