import Critical.TransitArcCellResponse
import Critical.FastDropCosts

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShiftedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShiftedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

theorem shifted_limit {R S U : ℝ → Op} {C J : Op} (hp : HasDerivAt R C 0)
    (hu : Tendsto U (𝓝[>] 0) (𝓝 J))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖S h‖ ≤ M)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), h⁻¹ • (R h - S h) = S h*(U h*R h)) :
    Tendsto (fun h => h⁻¹ • (S h - R 0)) (𝓝[>] (0:ℝ)) (𝓝 (C-R 0*J*R 0)) := by
  have hr : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := hp.continuousAt.continuousWithinAt
  have ht : Tendsto (fun h => R h - S h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h*(M*‖U h*R h‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul
          ((hu.mul hr).norm.const_mul M)
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [he,hs,self_mem_nhdsWithin] with h h₁ h₂ h₃
    have hh' : 0 < h := h₃
    have hm := (norm_mul_le (S h) (U h*R h)).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    rw [← h₁,norm_smul h⁻¹ (R h - S h),Real.norm_eq_abs,abs_inv,abs_of_pos hh',
      inv_mul_le_iff₀ hh'] at hm
    exact hm
  have hS : Tendsto S (𝓝[>] 0) (𝓝 (R 0)) := by
    simpa only [sub_sub_cancel,sub_zero] using hr.sub ht
  have hh : Tendsto (fun h => h⁻¹ • (R h - R 0)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hp).mono_left (nhdsGT_le_nhdsNE 0)).congr'
      (Eventually.of_forall fun h => ?_)
    rw [slope_def_module,sub_zero]
  rw [mul_assoc (R 0)]
  refine (hh.sub (hS.mul (hu.mul hr))).congr' ?_
  filter_upwards [he] with h h'
  rw [← h',← smul_sub,sub_sub_sub_cancel_left]

end Drop
end Critical.LinearFlow.Meter
