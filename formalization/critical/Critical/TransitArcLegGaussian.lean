import Critical.TransitArcLegFlat
import Critical.TransitArcLegBox
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.QuadraticTightnessNoiseHeat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegGaussianSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegGaussianProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)

theorem flat_half (ht : 0 < t) (hr : 0 < t/1024) : stripHeat flatLeg t = padded hr 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [flat_heat ht (by positivity),padded,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply,torusFourierHeat_repr,
    torusFourierHeat_repr,torusFourierHeat_repr,← mul_assoc]
  unfold torusHeatSymbol
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem gaussian_flat :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ {x y : UnitTorus}
    (p q : UnitTorus), dist p x ≤ w → dist q y ≤ w →
      ‖(compactTorusHeat4 1 (w^2/512) (p-q) : ℂ)‖ ≤
        B/w^4 * Real.exp (-(1:ℝ)*(dist x y/w)) := by
  obtain ⟨C,hc,h⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨C*512^2*Real.exp 3,by positivity,?_⟩
  intro w hw hu x y p q hp hq
  have hh : w^2/512 ≤ 1 := by linarith only [pow_le_one₀ hw.le hu (n:=2)]
  rw [Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ compactTorusHeat4 1 (w^2/512) (p-q) from periodHeat4Real_nonneg _ _ _)]
  refine (h (by positivity) hh (p-q)).trans ?_
  rw [dist_zero_right,← dist_eq_norm]
  have hd : dist x y/w ≤ dist p q/w+2 := by
    rw [div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
    linarith only [dist_triangle x p y,dist_triangle p q y,dist_comm p x,hp,hq]
  have he : Real.exp (-(dist p q^2)/(8*(w^2/512))) ≤
      Real.exp 3 * Real.exp (-(1:ℝ)*(dist x y/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp,
      show -(dist p q^2)/(8*(w^2/512)) = -64*(dist p q/w)^2 by field_simp;ring]
    linarith only [hd,sq_nonneg (dist p q/w-1),sq_nonneg (dist p q/w)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*(w^2/512)⁻¹^2)).trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
