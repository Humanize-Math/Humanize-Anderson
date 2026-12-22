import Critical.TransitArcGreenDistant
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcSmoothDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcSmoothVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot

variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain


open Alarm.Mass


theorem combine_fees {f W N A J : ℝ} (hn : 1 ≤ N) (ha : N ≤ A) (hw : 0 < w)
    (hW : 0 < W) (hD : 0 ≤ D) (hJ : 0 ≤ J)
    (hf : f ≤ D*(A⁻¹)^4 / w^6) (hg : f ≤ J*W^2 / w^6) :
    f ≤ W * ((D+J)*N^(-1/2:ℝ)/w^6) := by
  have hp := zero_lt_one.trans_le hn
  have ht := hn.trans ha
  have hu : A⁻¹ ≤ N^(-1/2:ℝ) := by
    refine (inv_anti₀ hp ha).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [←mul_div_assoc]
  rcases le_total W A⁻¹ with h|h
  · refine hg.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [sq,←mul_assoc,mul_comm J W,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_left hD)
      (h.trans hu) hW.le (by positivity)) hW.le
  · have h₀ := zero_lt_one.trans_le ht
    have h₁ : (A⁻¹)^4 ≤ A⁻¹*A⁻¹ := by
      rw [←sq]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) (by decide)
    refine hf.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_left_comm W]
    exact mul_le_mul (le_add_of_nonneg_right hJ)
      (h₁.trans (mul_le_mul h hu (by positivity) hW.le)) (by positivity) (by positivity)

theorem distant_pair (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Y : Type} [MeasurableSpace Y]
      (b : Contact Y β) {G : KineticMatrix} (hG : matrixCube G (1/8)), b.a = matrixHeat G hG →
      Alarm.Thermal.Slender (-b.s) → (∀ z : Y, Decay.Prepared (b.b.V z) (Real.exp (-b.s)) B) →
      ∀ (z z' : Y) (p : PT), let w := Real.exp (-b.s)
      ‖physicalHeatSmoothedKernel (cold b) (b.field z - b.field z') p‖ ≤
        D*(Arc.weight w p.1 p.2)^2/w^6 := by
  obtain ⟨D,hD,h⟩ := distant_mark hd hB
  refine ⟨D+D,by positivity,?_⟩
  intro Y _ b G hG ha hs hv z z' p w
  have he : physicalHeatSmoothedKernel (cold b) (b.field z-b.field z') p =
      physicalHeatSmoothedKernel (cold b) (b.field z) p -
      physicalHeatSmoothedKernel (cold b) (b.field z') p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [he,marked_pair,marked_pair]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,sub_sub_sub_cancel_right]
  exact (norm_sub_le _ _).trans ((add_le_add (h b hG ha hs z (hv z) p)
    (h b hG ha hs z' (hv z') p)).trans_eq (by unfold w;ring))

end Critical.Shield.Method.Vary.Gauge.Board.Green
