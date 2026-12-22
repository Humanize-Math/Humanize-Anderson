import PaperAlignment.DampedBoard

/-! A common measurement of the damped resolvent on the frozen strip.
The auxiliary discretization does not affect the measurement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointDetectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


namespace Gauge

theorem Room.transfer_same {s g : Gauge W φ m B A} (h : s.Room w) : g.Room w :=
  ⟨h.lo,h.hi,h.inside,h.principal,h.clip⟩

theorem Shot.same_detector {s g : Gauge W φ m B A} (p : s.Shot y) (p' : g.Shot y)
    {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) :
    p.detectorMean σ f = p'.detectorMean σ f := by
  funext u
  suffices hh : p.detector σ f u = p'.detector σ f u by
    rw [Shot.detectorMean,Shot.detectorMean,hh]
  funext z
  by_cases h : s.Room u
  · have h' : g.Room u := h.transfer_same
    rw [p.detector_pin f hσ h,p'.detector_pin f hσ h',p.same_contact h p' h' rfl]
  · have h' : ¬g.Room u := fun h' => h h'.transfer_same
    rw [Shot.detector,Shot.detector,dif_neg h,dif_neg h']

open Classical in
def stripDetector (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A σ : ℝ) (f : UnitTorusL2) :
    Input → ℝ :=
  if h : ∃ s : Gauge W φ m B A, s.Shot (-Critical.Budget.a*A) then
    h.choose_spec.detectorMean σ f else 0

theorem stripDetector_eq (p : s.Shot (-Critical.Budget.a*A))
    {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) :
    stripDetector W φ m B A σ f = p.detectorMean σ f := by
  have hh : ∃ s : Gauge W φ m B A, s.Shot (-Critical.Budget.a*A) := ⟨s,p⟩
  rw [stripDetector,dif_pos hh]
  exact hh.choose_spec.same_detector p hσ f

theorem stripDetector_formula (p : s.Shot (-Critical.Budget.a*A))
    {σ : ℝ} (hσ : 0 < σ) (f : UnitTorusL2) (h : s.Room w) :
    stripDetector W φ m B A σ f w = Trajectory.FirstContact.M (Seed.product P)
      (fun z => ⟪f,(h.seen p.bound p.arc).atDamping σ z f⟫_ℂ) := by
  rw [stripDetector_eq p hσ,p.detector_mean f h]

end Gauge

end Critical.Shield.Method.Vary
