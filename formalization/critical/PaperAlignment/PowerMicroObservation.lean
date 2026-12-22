import PaperAlignment.PowerMicroBridge

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def AllCells (h : s.Room w) (κ H : ℝ) :=
  ∀ j < s.grid.k, Crop W (s.grid.pos (j+1)) (h.mask j) κ A H

theorem full_observation {a : Course (Space Ω) m} {rates : Contact.Rates}
    (hx : AdmissibleRecord W φ q m 2 B J a)
    (hi : Inward a P R (rates.height φ β J))
    (hf : Through a P (-β*A) R) (he : a.r.logPoint a.r.k = -β*A) (hj : j < a.r.k) :
    ObservedRecord W φ q m 2 B J rates a j := by
  have hh : Face a (-β*A) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← he]
    exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
  have hu := (hf.near (by linarith only [hi.large]) hi.gap hh).1
  have ht := hi.reliable.2 _ hh.bound hu
  exact ⟨hx,fun i h => ht i (h.trans hj),fun i h => hu i (h.trans_le hj)⟩
end Critical.Shield.Method.Vary.Gauge.Room
end
