import PaperAlignment.PowerMicroRead
import Critical.AnnulusPowerBase
import Critical.TransitFlatIdentity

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

open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem terminal_trusted {x : State} {R T : ℝ} (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P (-β*A) R) : priorSafe (s.sample x) P s.grid.k := by
  let a := s.sample x
  have he : a.r.logPoint a.r.k = -β*A := final_radius a
  have hf : Face a (-β*A) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← he]
    exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
  exact hi.reliable.2 _ hf.bound (ht.near (by linarith only [hi.large]) hi.gap hf).1

theorem relaxed_price {a : Course (Space Ω) m}
    (ht : priorSafe a P a.r.k) (ha : Alarm.Regular a)
    (hj : j < a.r.k) (i : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j i).relaxed ≤ Real.exp (-(β/2)*a.i.length) := by
  refine (ht j hj i).trans ?_
  change Seed.deviation (a.site j i).i (a.site j i).x (a.site j i).τ
    ((a.site j i).r.t ((a.site j i).j + 1)) ≤ _
  rw [← (a.site j i).price]
  have hl : β/3 ≤ (a.site j i).margin := (ha.margin _ hj).1
  have he : -(Alarm.rate (a.site j i).margin) ≤ -(β/2) := by
    unfold Alarm.rate
    linarith only [hl,q.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he a.i.length_pos.le)

end Critical.Shield.Method.Vary.Gauge.Room
end
