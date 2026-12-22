import Critical.TransitArcJetEntry
import Critical.TransitArcOriginPoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcJetGapTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Tangent.Even
variable {U V : (ℕ → Ω) → Op} {c γ : ℝ}


variable {δ D₁ : ℝ}

def MatchedSwitch (h : s.Room (-A,x,0)) (hj : j < s.grid.k) (v : Input) (σ b C : ℝ) :=
  ∃ (U V : (ℕ → Ω) → Op) (d₀ : Shot.MotionData s U) (d₁ : Shot.MotionData s V)
    (c : ℝ), d₀.Transports (h.contact hj.le (s.grid.arc_right j)).G ∧
    d₁.Transports (h.contact hj (s.grid.arc_left (j+1))).G ∧
    h.SwitchJets U V c j v σ C ∧ h.SwitchSamples hj U V c v σ b

include hw in
theorem switch_gap (hj : j < s.grid.k) (hr : Board.ReadySwitch s)
    (hp : h.MarkedPanel hj γ) (hq : QuietBudget β b A C γ) (hσ : 0 ≤ σ)
    (hs : h.QuietSwitch j b) (hm : h.MatchedSwitch hj v σ b C)
    (ht : SpatialTail q A δ) (hδ : 0 < δ)
    (hg : JetCut.Geometry A (Real.sqrt (radiusTime (τ₀))))
    (he : JetCut.TailBudget A δ D₁ b)
    (hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (D₁*A)*σ)
    (hv : ∀ l ≤ s.grid.k, Capped ν₀ 4 (fun z => h.tangentJet l z v) (Real.exp (D₁*A)*σ)) :
    h.GapAt hj v σ b 0 1 := by
  obtain ⟨U,V,d₀,d₁,c,h₁,h₂,hu,hw'⟩ := hm
  refine ⟨U,V,d₀,d₁,c,c,h₁,h₂,h.switch_point hw hj hr hp hq hσ hs hu h₁ h₂ hw',?_⟩
  intro p hd
  have ha := (h.form_calibrated U c hw hj.le (s.grid.arc_right j) v).differentiated h₁
  have hb := (h.form_calibrated V c hw hj (s.grid.arc_left (j+1)) v).differentiated h₂
  rw [←hb,←ha]
  have hpos := Alarm.Mass.pos (τ₀)
  have hleft := h.distant_entry hw hj.le (s.grid.arc_right j) ht hδ hr hq.beta hg hk
    (hv j hj.le) p hd
  have hright := h.distant_entry hw hj (s.grid.arc_left (j+1)) ht hδ hr hq.beta hg hk
    (hv (j+1) hj) p hd
  have hu' : radiusTime (τ₀) ≤ 1 := by rw [jump_clock hj]; exact s.grid.unit _ hj
  have hf := he hpos hu' (hr.2.2 h hj.le (s.grid.arc_right j)).start hσ
  exact (norm_sub_le _ _).trans (((add_le_add hright hleft).trans hf).trans
    (le_add_of_nonneg_left (by positivity)))

end Room
end Gauge
end Critical.Shield.Method.Vary
