import Critical.TransitSparseAlign
import Critical.AnnulusPropagate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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
variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}

namespace Prefix

local instance transitSparseJointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitSparseJointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

private def chordAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {i : ℕ} (c : Fin (i+1) → Channel) (π : ℕ → H →L[ℝ] RealTorusL2)
    (t : ℕ → ℝ) (u : ℕ → ℕ → Ω) (z : ℕ → Ω) (d : H) :=
  Chord t (fun n => Channel.record W c (u n)) (fun _ => Channel.record W c z)
    (Channel.record W c z) (fun l => (c l).lift (π l d))

theorem channels (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) : h₁.channels j = h₂.channels j := by
  funext i
  simp only [Room.channels]
  split
  · rfl
  simp only [h.same,(h.common i (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hj)).2]

/-- At every shared pre-insertion face the two a.e. prescribed joint
directional derivatives coincide, even when the differentiable versions
were selected separately. -/
theorem joint (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) (π : ℕ → H →L[ℝ] RealTorusL2) :
    h₁.jointRate π j =ᵐ[ν₀] h₂.jointRate π j := by
  have ht := (h.prior j hj).le
  have hp := (h₁.observed π hj.le).and (h₂.observed π ht)
  filter_upwards [hp] with z hz
  refine ContinuousLinearMap.ext fun d => ?_
  obtain ⟨τ,a,hu,ha,hc⟩ := restricted_path (h₁.shifts_tape j) (h₁.measured_tape j) hp
    (h₁.tape j z) (h₁.combined π j d)
  have hc' : chordAt W (h₂.channels j) π τ a z d := by
    rw [← h.channels h₁ h₂ hj]
    exact hc
  have l := (h₁.leg hj.le hz.1 (fun n => (ha n).1) hu hc).slope
  have r := (h₂.leg ht hz.2 (fun n => (ha n).2) hu (d:=d) hc').slope
  simp only [h.potential h₁ h₂ hj] at l
  exact l.unique r

end Prefix

end Gauge
end Critical.Shield.Method.Vary
