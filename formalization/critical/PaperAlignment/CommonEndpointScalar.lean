import PaperAlignment.CommonEndpointDetector
import PaperAlignment.CommonEndpointDomain

/-! A single smooth field for any prescribed finite family of damped
resolvent readings, including the height n^(-70). The threshold scale is
independent of the size and choice of the family. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
open Trajectory (Sensors)
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {ι : Type} [Finite ι]

def DetectorInputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C E : ℝ) : Prop :=
  ∀ {n : ℕ} {A M θ : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Gauge.Board s w N θ M),
    ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
    ∀ v, Shooting.Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T v → d.ScalarTests v E

def DetectorTrack (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N η : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η) (k : ι → ℝ) (f : ι → UnitTorusL2) : Prop :=
  let A := max N (n:ℝ)
  ∀ i, v.Controls (PaperField.Region r N n η)
    (Gauge.stripDetector W φ m B A ((k i ^ 70)⁻¹) (f i)) (Real.exp (-A/200))

theorem DecayOnStrip.detectors (hd : DecayOnStrip W φ m B J R N C θ M r)
    (ht : DetectorInputs W φ m B J R N C E)
    (hn : 0 < N) (hj : 0 < J) (he : 0 < η) (ha : activeStrip N n) (hl : N < (n:ℝ)+1)
    (k : ι → ℝ) (f : ι → UnitTorusL2)
    (hk : ∀ i, k i ∈ Icc 1 (4 * max N (n:ℝ))) (hf : ∀ i, ‖f i‖ ≤ E) :
    let a := dampedRules W φ m B J R C r
    ∃ v : PaperField a N n η, DetectorTrack W φ m B N η n a v k f := by
  intro a
  let A := max N (n:ℝ)
  have hp : 0 < A := hn.trans_le (le_max_left _ _)
  let F (i : ι) := Gauge.stripDetector W φ m B A ((k i ^ 70)⁻¹) (f i)
  apply Rules.paper_with_readings (F:=F) (dampedDomain_compact W φ m B J R N n)
    hn he (Real.exp_pos (-A/100)).le (Real.exp_lt_exp.mpr (by linarith only [hp]))
  intro w hw
  have hw' : w ∈ dampedDomain W φ m B J R N n := hw
  have hm := dampedDomain_near hw'
  have hc : ActiveCenter W φ m B J R N n w := ⟨hl,hm⟩
  have hfloor := (hm.floor_eq hn).resolve_right (ne_of_lt hl)
  obtain ⟨s,d,v,hv,hg,_⟩ := hd n ha w (dampedDomain_box hw') hc
  have hq := (Gauge.Plate.coupling (hm.plate hj hn) hn (le_max_left _ _)).2
  refine ⟨v,hv.speed hn hq (le_max_right _ _),
    hg.filter_mono (nhdsWithin_mono _ dampedDomain_box),?_⟩
  intro i
  have hσ : 0 < ((k i ^ 70)⁻¹) := by
    have := zero_lt_one.trans_le (hk i).1
    positivity
  have hh := ht d hc hfloor rfl v hv (k i) (hk i).1 (hk i).2 (f i) (hf i)
  unfold F A
  rw [Gauge.stripDetector_eq (s.endShot d.fit d.small) hσ]
  exact ⟨hh.1,hh.2.1⟩

end Critical.Shield.Method.Vary
