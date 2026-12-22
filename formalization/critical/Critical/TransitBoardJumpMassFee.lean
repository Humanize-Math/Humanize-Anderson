import Critical.TransitArcJetMotion
import Critical.TransitBoardJumpQuiet

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
open TwoLoop.Return.Difference.Fourth (even)
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Tap → Slot Ω} {Y Z : Channels Ω} {s : ℝ}

theorem switch_mass [IsFiniteMeasure μ] (hu : Line μ U) (hv : Line μ V)
    (hy : bands U = slots s Y) (hz : bands V = slots s Z) (hs : 0 < s) (ht : s ≤ 1) :
    s * |paired μ Z 0 - paired μ Y 0| ≤
      4000257 * (20480*(2048*amount μ (switch Set.univ U V) s)) := by
  have hw : Line μ (switch Set.univ U V) := hv.gap hu MeasurableSet.univ
  have he := ((density_mean hw (le_refl (amount μ (switch Set.univ U V) s))).stencil hs).variation
  change Variation (paired μ (bands (switch Set.univ U V))) s s _ at he
  rw [paired_switch hu hv,hz,hy,smooth_slots,smooth_slots] at he
  have ht' : smooth s (paired μ Z - paired μ Y) =
      smooth s (paired μ Z) - smooth s (paired μ Y) := by
    funext k
    simp only [smooth,Pi.sub_apply,mul_sub]
  rw [← ht'] at he
  exact (restore_thermal he hs ht).scalar


end Critical.Tangent.Cubic.Warm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpMassFee : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance boardJumpMassFeeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)




include hw in
theorem switch_mass_estimate (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) :
    radiusTime (τ₀) * |Cubic.paired ν₀ (h.records σ X (j+1) (τ₀)) 0 -
      Cubic.paired ν₀ (h.records σ X j (τ₀)) 0| ≤
      4000257*(20480*(2048*h.switchCharge hj (forward σ x.2.1 X))) := by
  let v := forward σ x.2.1 X
  have hl := s.grid.arc_right j
  have hr := s.grid.arc_left (j+1)
  have hc : radiusTime (τ₀) ≤ 1 := by rw [jump_clock hj]; exact s.grid.unit _ hj
  have hu := h.form_line hw hj.le hl v
  have hv := h.form_line hw hj hr v
  have hm := switch_mass hu hv (h.form_bands hj.le hl σ X) (h.form_bands hj hr σ X)
    (Alarm.Mass.pos _) hc
  rw [jump_charge hu hv] at hm
  exact hm


end Room
end Gauge
end Critical.Shield.Method.Vary
