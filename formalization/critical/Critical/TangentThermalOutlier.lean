import Critical.TangentThermalStill
import Critical.TangentThermalStripTime
import Critical.TangentThermalRoot
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalOutlierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

variable {d} {c γ : ℝ} {i l : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shorten_covered {f : (ℕ → Ω) → ℂ}
    (h : Capped ν₀ 16 f H) {E : Set (ℕ → Ω)} (he : MeasurableSet E) :
    Capped ν₀ 8 (E.indicator f) (H*((ν₀).real E)^(1/(8:ℝ)-1/16)) := by
  obtain ⟨F,hF,hf⟩ := h
  have hh := hF.shorten (by decide : 8 ≤ 16) (by decide) E
  simp only [Nat.cast_ofNat] at hh
  exact release_early ⟨F,hh,ae_mono Measure.restrict_le_self hf⟩ he le_rfl

theorem Scalable.charge_strip (h : d.Scalable X H c)
    (hj : i+1 < endIndex) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : (h₀).Port hl ht γ) (hn : Regime C N θ)
    (hil : indices i ≤ l) (hf : Room.Strip (s:=s) (indices i) l)
    (p : Ends) (ha : d.Allow X hj H)
    (hs : t ∈ Icc (rtime (i+1)) (rtime (i+2)))
    (hw : (h₀).Few l 1 (Real.exp (-(1/100)*A)))
    (hb : ∀ {E : ℝ}, 0 ≤ E → E ≤ Real.exp (-(1/100)*A) →
      (Cubic.Warm.reach N*H/(radiusTime t)^3/16 + stripAllowance A c γ*H) +
        (Real.exp (A/2000)*H/(radiusTime t)^3)*E^(1/(8:ℝ)-1/16) ≤
          Cubic.Warm.reach N*H/(radiusTime t)^3/4)
    (hF : Capped ν₀ 16 (d.testedMark X (lagged hj) hl ht p)
      (Real.exp (A/2000)*H/(radiusTime t)^3)) :
    Capped ν₀ 8 (d.testedMark X (lagged hj) hl ht p)
      (Cubic.Warm.reach N*H/(radiusTime t)^3/4) := by
  have hi : i ≤ endIndex := by omega
  obtain ⟨E,hE,h₁,h₂⟩ := hw p
  have hh := h.still hi hl ht hr hβ hp hn hil hf p E h₂
  have hu := release_early ((ha hl ht hs p).mono_measure (Measure.restrict_mono
    (Shot.later_safe (h₀) hil) le_rfl)) ((h₀).safe_meas hl) (by decide : 8 ≤ 128)
  have he := shorten_covered hF hE
  refine ((hu.add hh (by decide)).split he (by decide) ?_).mono (hb measureReal_nonneg h₁)
  filter_upwards with z
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_mem (Set.mem_compl hz),Pi.sub_apply,
    add_sub_cancel,norm_zero,add_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
