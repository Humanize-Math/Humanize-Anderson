import Critical.TangentThermalPoint

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalRejectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (hu : a.S ≤ 1)

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

open Critical.Shield.Alarm

/-- Actual compensated mark on the set where the physical line is differentiated.
Outside that set the Gaussian transport is kept in the derivative calculation. -/
def keptMark (p : Ends) (z : Z) :=
  E.indicator (fun y =>
    -⟪a.G y (markedSource a p.1),
      (insertion a y v + (M y - (c:ℂ) • U y)*a.G y) (markedSource a p.2)⟫_ℂ) z

theorem rejected_mark (p : Ends) :
    (adjustedProbe a hu E M U v c (Cubic.Warm.sample p)).tangent - keptMark a E M U v c p =
      Eᶜ.indicator (fun z =>
        ⟪a.G z (markedSource a p.1),
          (c • U z) (a.G z (markedSource a p.2))⟫_ℂ) := by
  funext z
  rw [Pi.sub_apply,keptMark]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,adjusted_read _ _ _ _ _ _ _ _ _ hz,sub_self,
      Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h => h hz)]
  rw [Set.indicator_of_not_mem hz,sub_zero,Set.indicator_of_mem (Set.mem_compl hz)]
  simp only [adjustedProbe,probeRead,Set.indicator_of_not_mem hz,zero_sub]
  change -((c:ℂ)*physicalHeatSmoothedKernel
    (show 0 < a.S/2/32 by have := a.positive; positivity)
    (adapted a.a a.positive hu a.base
      (recoil a (-(a.G z*U z*a.G z)))) p) = _
  rw [physicalHeatSmoothedKernel,adapted,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,hat_source,hat_source,
    recoil,ContinuousLinearMap.smul_apply,inner_smul_right,
    ContinuousLinearMap.neg_apply,inner_neg_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← green_symm,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
  have h₀ := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  have h₁ := Complex.ofReal_ne_zero.mpr a.positive.ne'
  push_cast
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
