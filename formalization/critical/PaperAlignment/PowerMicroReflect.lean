import PaperAlignment.PowerMicroPulse
import Critical.ResetCompare
import Critical.MeterAbsolute
import Critical.ContactQuarterMedium
import Critical.AlarmRealVector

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


open Board Board.Green Tangent.Even Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem terminal_real {a : Course (Space Ω) m}
    (ho : AdmissibleRecord W φ q m 2 B J a) {y : Contact (Space Ω) β}
    (hy : Reset.Solution a j t y) (z : Space Ω) (f : UV) :
    unitTorusL2Conjugation (courseField a j t z f) =
      courseField a j t z (unitTorusL2Conjugation f) := by
  have hr : Alarm.Reflects (y.T z) := by
    rw [← y.local_operator,hy.symbol,hy.phase]
    exact ho.origin.reflects _ _ y.positive
  have hi (u) : unitTorusL2Conjugation (y.G z u) = y.G z (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨y.G z u,(y.inverse z).inDomain _⟩
    have hc := (y.inverse z).inverse_apply (unitTorusDomainConjugation l)
    rw [hr,show y.T z l = u from (y.inverse z).apply_inverse _] at hc
    exact hc.symm
  have hk (g) : unitTorusL2Conjugation (y.b.V z g) =
      y.b.V z (unitTorusL2Conjugation g) := by
    rw [hy.phase]
    exact ho.origin.real j z g
  rw [hy.field_eq]
  simp only [Contact.field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]

theorem actual_real {x : State} (hx : Trajectory.Body.Safe β J A x)
    (ht : Face (s.sample x) t j) (z : Space Ω) (f : UV) :
    unitTorusL2Conjugation (courseField (s.sample x) j t z f) =
      courseField (s.sample x) j t z (unitTorusL2Conjugation f) := by
  obtain ⟨y,hy⟩ := Reset.actual_on s hx ht
  exact terminal_real (s.valid hx) hy z f
end Critical.Shield.Method.Vary.Gauge.Room
end
