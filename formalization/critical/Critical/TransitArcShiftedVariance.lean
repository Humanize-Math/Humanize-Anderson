import Critical.FastDropBalance
import Critical.TransitArcSpreadLimit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShiftVarSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShiftVarOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

open Shield.Method.Vary.Gauge ProbabilityTheory

theorem right_variance {Y : ℝ → Ω → ℝ} (hx : MemLp X 2 μ)
    (hy : ∀ᶠ h in 𝓝[>] (0:ℝ), MemLp (Y h) 2 μ ∧ variance (Y h) μ ≤ B^2)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun h => Y h z) (𝓝[>] 0) (𝓝 (X z))) :
    variance X μ ≤ B^2 := by
  obtain ⟨θ,hθ⟩ := (𝓝[>] (0:ℝ)).exists_seq_tendsto
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hθ.eventually hy)
  have he : (2*B/1)^2/4 = B^2 := by ring
  have hh : ∀ n : ℕ, firstSpread μ (Y (θ (n+k))) (2*B) 1 := by
    intro n
    obtain ⟨hm,hv⟩ := hk (n+k) (by omega)
    rw [variance_eq_integral hm.aestronglyMeasurable.aemeasurable] at hv
    refine ⟨∫ z, Y (θ (n+k)) z ∂μ, (hm.sub (memLp_const _)).integrable_sq,?_⟩
    rw [he]
    exact hv
  have hl : firstSpread μ X (2*B) 1 := by
    refine firstSpread.limit hh ?_
    filter_upwards [ht] with z hz
    exact hz.comp (hθ.comp (tendsto_add_atTop_nat k))
  obtain ⟨c,_,hb⟩ := hl
  exact (variance_from_square hx c).trans (hb.trans_eq he)

end Drop
end Critical.LinearFlow.Meter
