import Critical.TransitArcFourthSafe
import Critical.TransitHeatRolling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLawAlignmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β


variable {g : Gauge W φ m B M}

theorem Shot.aligned_law (p : s.Shot y) (r : g.Shot y) (hw : s.Room (-M,x,0))
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊)
    {a : c₀} (hs : Solution (g.sample x) (g.grid.firstFace y) y a) :
    ∀ k, IdentDistrib (p.harmonic k (-M,x,0)) (switchModes a y k) ν₀ (supply P) := by
  have hx := (s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1
  have hu := p.arc.2.trans (s.grid.log_terminal _)
  have hv := r.arc.2.trans (g.grid.log_terminal _)
  obtain ⟨hj,ht⟩ := s.grid.first_match g.grid (s.matching_start g he) hx hu hv
  have hh := s.rolling_sync g x hl he
  have hpre : (s.rolling M x).pre (s.grid.firstFace y) = (g.sample x).pre (s.grid.firstFace y) :=
    hh.phase _ (fun l h => (ht l h).trans (congrFun (g.mesh_eq x).2.symm l))
  rw [hj] at hpre
  have ha : Solution (s.rolling M x) (s.grid.firstFace y) y a := by
    refine ⟨hs.symbol.trans hh.symbol.symm,?_,hs.time,hs.short,hs.unit,hs.potential⟩
    rw [hj,hpre,hs.phase]
  exact (p.rolling_law hw (neg_neg M).symm hl ha).2

end Gauge
end Critical.Shield.Method.Vary
