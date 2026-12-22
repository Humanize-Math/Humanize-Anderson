import Critical.FastFluxStep

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

namespace Drop
variable {R S U : ℝ → Op} {p q : Op} {r : ℝ}

/-- The two exterior vectors are frozen at the base point. We only need
continuity of the insertion in operator norm. -/
theorem frozen (h : ∀ᶠ u in 𝓝 r, R u-S u = S u*U u*R u)
    (hu : ContinuousAt U r) (hp : HasDerivAt R p r) (hq : HasDerivAt S q r) :
    HasDerivAt (fun u => S r*U u*R r) (p-q-q*U r*R r-S r*U r*p) r := by
  have hv := hu.tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
  have hr := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
  have hf := hasDerivAt_iff_tendsto_slope.mp hq
  have hg := hasDerivAt_iff_tendsto_slope.mp hp
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' ?_ (((hg.sub hf).sub ((hf.mul hv).mul hr)).sub
    ((hv.const_mul (S r)).mul hg))
  filter_upwards [h.filter_mono (nhdsWithin_le_nhds (s := {r}ᶜ))] with x hx
  simp only [slope_def_module]
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,← smul_sub,← smul_sub]
  congr 1
  rw [show R x - R r - (S x-S r) = (R x-S x)-(R r-S r) by abel,
    hx,h.self_of_nhds,sub_mul,sub_mul,mul_sub]
  abel

theorem frozen_move {A B C : Op} (h : A-B = B*C*A) (J : Op) (σ : ℝ) :
    movingPulse A J p σ - movingPulse B J q σ =
      movingPulse B J q σ*C*A + B*C*movingPulse A J p σ +
        σ⁻¹ • (p-q-q*C*A-B*C*p) := by
  have hh : A*J*A - B*J*B = B*J*B*C*A + B*C*(A*J*A) := by
    calc
      _ = B*J*(A-B) + (A-B)*(J*A) := by
        rw [mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]
        abel
      _ = _ := by rw [h]; simp only [mul_assoc]
  simp only [movingPulse,sub_mul,mul_sub,smul_sub,smul_mul_assoc,mul_smul_comm]
  conv_lhs => rw [show A*J*A = B*J*B*C*A + B*C*(A*J*A) + B*J*B from sub_eq_iff_eq_add.mp hh]
  abel

end Drop
end Critical.LinearFlow.Meter

