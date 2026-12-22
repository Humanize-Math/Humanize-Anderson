import Critical.TransitArcLegTailPair
import Critical.TransitArcShellRapid

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailScaleSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcTailScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailScaleProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)



variable {α β C : ℝ}



open Trajectory.FirstContact.Outer.Residual

theorem rapid_kernel (hβ : 0 < β) :
    ∃ B κ : ℝ, 0 ≤ B ∧ 0 < κ ∧ ∀ {w t : ℝ}, 0 < w → w ≤ 1 → w^2 = t →
      ∀ (hr : 0 < t/512) {M : Op} {C : ℝ}, Rapid M w C β → 0 ≤ C →
      ∀ p q : UnitTorus, ‖physicalHeatSmoothedKernel hr M (p,q)‖ ≤
        B*C/t * Real.exp (-κ*(dist p q/w)) := by
  let k := min β (1/2)
  have hk : 0 < k := lt_min hβ (by norm_num)
  have hu : 2*k ≤ 1 := by linarith only [show k ≤ 1/2 from min_le_right _ _]
  obtain ⟨B,hb,h⟩ := spatial_kernel hk hu
  refine ⟨B*Real.exp (8*β),k,by positivity,hk,?_⟩
  intro w t hw h₁ ht hr M C hm hc p q
  subst t
  refine (h hw h₁ hr (shell_rapid hm hw) (min_le_left _ _) (by positivity) p q).trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
