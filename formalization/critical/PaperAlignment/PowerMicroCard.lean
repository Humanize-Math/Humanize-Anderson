import PaperAlignment.PowerMicroCount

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


open Spatial
theorem few_to_radii {a : Course (Space Ω) m} {Q D H : ℝ} {K : ℕ}
    (hD : 0 ≤ D) (hK : 24 < (1+q.setup.g)^K) (ha : 0 ≤ A) (he : a.N = A)
    (hc : Spatial.Few (supply P) (flagged a W a.r.k (-β*A) (4+2*D)) (max 1 Q*A) H) :
    ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-Q*A) ∧
      ∀ z ∉ E, ∀ y : UnitTorus, ((activeRadii W a D z y).card:ℝ) ≤ (1+H)*K := by
  obtain ⟨E,hE,hp,hh⟩ := hc
  refine ⟨E,hE,hp.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · have hh : Q ≤ 22*max 1 Q := by linarith only [le_max_left 1 Q,le_max_right 1 Q]
    rw [← mul_assoc,neg_mul 22]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hh) ha
  intro z hz y
  have he' : a.r.t a.r.k ≤ Real.exp (2*(-β*A)) := by
    rw [a.r.stop,he]
    exact le_of_eq (congrArg Real.exp (by ring))
  exact active_count (z:=z) (x:=y) (W:=W) (a:=a) (T:=-β*A) hD he' hK
    (fun n => hh z hz n y)
end Critical.Shield.Method.Vary.Gauge.Room
end
