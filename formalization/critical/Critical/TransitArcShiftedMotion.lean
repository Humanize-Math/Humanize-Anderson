import Critical.TransitArcShiftedLimit

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcActiveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcActiveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

def shiftBy (r σ h : ℝ) := r+h*σ⁻¹

theorem shiftBy_tendsto (r σ : ℝ) : Tendsto (shiftBy r σ) (𝓝[>] 0) (𝓝 r) := by
  simpa only [shiftBy,zero_mul,add_zero] using
    (((show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const σ⁻¹).const_add r)

theorem shift_screen (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1) :
    Tendsto (screenStep t a L) (𝓝[>] 0) (𝓝 (screenJet t a L)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw : Tendsto (fun h : ℝ => 4096/t*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (4096/t)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ) < 1/32 by norm_num))] with h hh hu
  exact screenStep_error ht ha hl hh hu

def stepped (b : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (σ h : ℝ) (z : Ω) : Op :=
  reaction (b (shiftBy r σ h)) t (a + h • L) z

theorem step_motion (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Secure (b u) t a M)
    (h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), Secure (b (shiftBy r σ h)) t (a + h • L) M)
    (hp : HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    Tendsto (fun h : ℝ => h⁻¹ • (stepped b r t a L σ h z - reaction (b r) t a z))
      (𝓝[>] 0) (𝓝 (motion (b r) t a L P σ z)) := by
  let R (h : ℝ) := reaction (b (shiftBy r σ h)) t a z
  have he : R 0 = reaction (b r) t a z := by simp [R,shiftBy]
  have hd : HasDerivAt R (σ⁻¹ • P z) 0 := by
    have hc : HasDerivAt (shiftBy r σ) σ⁻¹ 0 := by
      simpa only [shiftBy,one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const σ⁻¹).const_add r)
    exact (show HasDerivAt (fun u => reaction (b u) t a z) (P z) (shiftBy r σ 0) by
      simpa [shiftBy] using hp).scomp _ hc
  unfold motion movingPulse
  rw [← he]
  refine shifted_limit hd (shift_screen ht ha hl) (h₂.mono fun _ h => (h.solve z).2) ?_
  filter_upwards [h₂,(shiftBy_tendsto r σ).eventually h₁] with h hh hu
  rw [← Complex.coe_smul]
  exact screenStep_identity hu hh z

end Drop
end Critical.LinearFlow.Meter
