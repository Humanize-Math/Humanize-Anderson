import PaperAlignment.CommonPhiMicroIntegral
import Critical.JointScanOdd

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


open OffBall.Source.Boot
variable {Ω : Type} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff) {B : ℝ}

theorem centered_seed (hB : 0 ≤ B) :
    (∫ z, clampedPotential B i.strength i.ε (φ.sample W i.ε z) ∂(Q:Measure Ω)) = 0 := by
  let clip : C(ℂ, ℂ) :=
    ⟨fun z => ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * z.re)) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
        (continuous_const.mul Complex.continuous_re)))⟩
  have hc : Continuous (clampedPotential B i.strength i.ε) := ContinuousMap.continuous_postcomp clip
  rw [←integral_map (φ.measurable_sample W i.ε).aemeasurable hc.aestronglyMeasurable,
    ←Resampling.field_law φ W i,integral_map (Resampling.field_measurable φ W i).aemeasurable
      hc.aestronglyMeasurable]
  exact field_zero W φ i hB

theorem seed_integrable (hB : 0 ≤ B) :
    Integrable (fun z => clampedPotential B i.strength i.ε (φ.sample W i.ε z))
      (Q:Measure Ω) := by
  let clip : C(ℂ, ℂ) :=
    ⟨fun z => ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * z.re)) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
        (continuous_const.mul Complex.continuous_re)))⟩
  have hc : Continuous (clampedPotential B i.strength i.ε) := ContinuousMap.continuous_postcomp clip
  refine (integrable_const (B/i.ε^2)).mono'
    (hc.measurable.comp (φ.measurable_sample W i.ε)).aestronglyMeasurable ?_
  filter_upwards with z
  exact (ContinuousMap.norm_le _ (by positivity)).mpr (clampedPotential_abs_le hB _ _)

theorem initial_mean (hB : 0 ≤ B) (c : ℝ) :
    readMode (∫ z, -initialEffectivePotential B i.strength i.ε c (φ.sample W i.ε z)
      ∂(Q:Measure Ω)) = c := by
  let T := torusMultiplicationCLM (L:=1)
  let b := ContinuousMap.const UnitTorus (c:ℂ)
  let Y := fun z => clampedPotential B i.strength i.ε (φ.sample W i.ε z)
  have he (z) : -initialEffectivePotential B i.strength i.ε c (φ.sample W i.ε z) =
      -(T (Y z-b)) := rfl
  simp_rw [he]
  have hi : Integrable Y (Q:Measure Ω) := seed_integrable W φ i hB
  have hz : (∫ z, Y z ∂(Q:Measure Ω)) = 0 := centered_seed W φ i hB
  have hi' : Integrable (fun z => Y z-b) (Q:Measure Ω) := hi.sub (integrable_const _)
  rw [integral_neg,T.integral_comp_comm hi',integral_sub hi
    (integrable_const b),hz,zero_sub,T.map_neg,neg_neg,integral_const,
    measureReal_univ_eq_one,one_smul]
  have hb : T b Mass.unitVector = (c:ℂ) • Mass.unitVector := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe b Mass.unitVector,
      Lp.coeFn_smul (c:ℂ) Mass.unitVector] with x hx hs
    change torusMultiplication b Mass.unitVector x = _
    rw [hx,hs]
    rfl
  change (⟪Mass.unitVector,T b Mass.unitVector⟫_ℂ).re = _
  rw [hb,inner_smul_right,inner_self_eq_norm_sq_to_K,
    show ‖Mass.unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _]
  simp

end Micro
end PhiPlane
end Critical.Shield.Prescribed
