import PaperAlignment.PowerMicroGate
import Critical.AnnulusBallTransfer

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
open Alarm.OffBall

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {μ : Measure Z} [IsFiniteMeasure μ] {ν : Measure Y}

def broaden (V : Y → Op) (E : Set Y) (t d : ℝ) :=
  {z | ∃ u ∈ E, t*‖V z - V u‖ < d}

theorem broaden_meas {V : Y → Op} (hV : Measurable V) (E : Set Y) (t d : ℝ) :
    MeasurableSet (broaden V E t d) := by
  let G (u : Y) := {T : Op | t*‖T - V u‖ < d}
  have hg (u : Y) : IsOpen (G u) :=
    isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm) continuous_const
  have he : broaden V E t d = V ⁻¹' (⋃ u ∈ E, G u) := by
    ext z
    simp only [broaden,G,mem_preimage,mem_setOf_eq,mem_iUnion,exists_prop]
  rw [he]
  exact hV ((isOpen_iUnion fun u => isOpen_iUnion fun _ => hg u).measurableSet)

theorem broaden_cost (a : Alarm.Site Z m) {F : Z → Y} {V : Y → Op}
    (hV : Measurable V) (hF : MeasurePreserving F μ ν) (he : ∀ᵐ u ∂μ, V (F u) = a.b.V u)
    {E : Set Y} (hE : ∀ z ∈ E, ∃ u ∈ a.event, V z = a.b.V u)
    (hu : ∀ u, Screen.Lower a.a (Screen.form (a.b.A u)) (a.r.t (a.j+1)) (10*q.setup.δ)) :
    ν.real (broaden V E (a.r.t (a.j+1)) (gateWidth m)) ≤ μ.real a.relaxed := by
  rw [← hF.measureReal_preimage (broaden_meas hV _ _ _).nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [he] with z hz
  rintro ⟨y,hy,hh⟩
  obtain ⟨u,ht,h₁⟩ := hE y hy
  rw [hz,h₁] at hh
  exact alarm_relax a hh.le (hu u) (hu z) ht

end Critical.Shield.Method.Vary.Gauge.Room
end
