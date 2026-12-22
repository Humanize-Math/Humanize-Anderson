import PaperAlignment.PowerLensRangeProbe
import PaperAlignment.PowerLensUniformPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensUniformPeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces Metric
local notation "ell" => M*Real.log N

local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
variable {δ : ℝ} (hδ : 0 < δ)


open Shot
theorem width_peak {D : ℝ} (hj : j < endIndex)
    (hu : δ < 1/16) (h : ∀ p : PT, Bound ν₀ 256 (d.shortEntry hδ hj X p) D) :
    d.shortPeak hδ hj X ≠ ⊤ ∧ d.sourcePeak hj X ≤ d.shortPeak hδ hj X := by
  have he : d.shortPeak hδ hj X ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b:=ENNReal.ofReal D) ?_ ENNReal.ofReal_lt_top)
    exact iSup_le fun p => by simpa only [Nat.cast_ofNat] using ((h p).limit (by decide : 128 ≤ 256)).upper
  have hy (q : PT) : Bound ν₀ 128 (d.shortEntry hδ hj X q) (d.shortPeak hδ hj X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,(h q).measured,?_⟩
    rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortEntry hδ hj X p) 128 ν₀) q
  refine ⟨he,iSup_le fun p => ?_⟩
  have hm₀ := Probe.range_monotone (d.site hj.le).positive hδ hu
    (d.current_global_meas hj.le hj.le X) p hy
  have hv := hm₀.upper
  rw [ENNReal.ofReal_toReal he,Nat.cast_ofNat] at hv
  exact hv

theorem width_peak_higher (hj : j < endIndex) (X : TangentV)
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hδ' : δ < 1/16) :
    d.shortPeak hδ hj X ≠ ⊤ ∧ d.sourcePeak hj X ≤ d.shortPeak hδ hj X := by
  have hA := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hy
  let a := d.site hj.le
  let p := s.scheduled d.fit d.small hj.le
  let Y := Real.exp ((historyExponent m+52)*A)*H
  let D := 4/β^2 / a.S
  have ht := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hF : Capped ν₀ 256 (d.current hj.le hj.le X) (D*(3*Y)) :=
    (d.current_256 hj.le hj.le X (hh.2.1 _ p.bound) (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hu : a.S ≤ 1 := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  refine d.width_peak hδ hj (D:=shortProbeConstant δ * (D*(3*Y))) hδ' ?_
  intro x
  have hm : AEStronglyMeasurable (d.shortEntry hδ hj X x) ν₀ := by
    rw [d.short_entry_scheduled]
    exact d.shortRow_measured hδ _ _ _ _ _
  refine (hF.weighted (show 0 ≤ shortProbeConstant δ from sq_nonneg _) ?_).bound hm
  exact .of_forall fun z => short_report_norm hδ ht hu
    (by linarith only [hδ']) (d.current hj.le hj.le X z) x

end Board
end Gauge
end Critical.Shield.Method.Vary
end
