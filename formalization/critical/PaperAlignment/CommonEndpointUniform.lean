import PaperAlignment.CommonEndpointReading
import PaperAlignment.ReferenceFields
import PaperAlignment.FiniteAnchorComplete

/-! Uniform in the prescribed damped sample list. Each selected field
works also for all admissible fixed measurement matrices and Fourier tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def DetectorFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K M : ℝ), 0 < M ∧
    0 < θ ∧ θ ≤ 1/5000 ∧ r.δ ≤ 1/400 ∧ 0 ≤ K ∧ Gauge.MeasuredClocks W φ m B J R ∧
    ∀ ε > (0:ℝ), ∀ E : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      ClosedPowerRegular W φ m B J R N ε ∧ PowerWindow W φ m B J R N ε ∧
      DecayOnStrip W φ m B J R N C θ M r ∧
      PowerPointTests W φ m B J R N C θ M Z K α E ε r ∧
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      DetectorExact W φ m B J R N n ∧ DetectorRegular W φ m B J R N E n ∧
      ∀ (ι : Type) [Finite ι] (k : ι → ℝ) (f : ι → UnitTorusL2),
      (∀ i, k i ∈ Icc 1 (4 * max N (n:ℝ))) → (∀ i, ‖f i‖ ≤ E) →
      let u := dampedRules W φ m B J R C r
      let η := 1/Real.sqrt (2*N)
      ∃ v : PaperField u N n η, DetectorTrack W φ m B N η n u v k f ∧
        DetectorEstimates W φ m B J R α C θ K Z N n r v ∧
        PowerTrack W φ m B J R N η ε n u v ∧ ClosedPowerTrack W φ m B J R N η ε n u v

theorem detector_fields (hd : Trajectory.Chart.DampedJoint φ W m B α)
    (hu : β ≤ 1/100000000) (hb : 0 < B) (d : Family m)
    (hc : Trajectory.Chart.ClockFamily W φ m B) : DetectorFields W φ m B α := by
  refine ((hd.and_eventually hc).and_eventually (hc.measured hu hb d)).mono ?_
  rintro R ⟨⟨hR,hc⟩,hm⟩
  refine (((hR.and_eventually hc).and_eventually hm).and_eventually
    (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro J ⟨⟨⟨⟨r,C,θ,M,hM₀,hθ,hθ',hδ,⟨K,hK,hlaw⟩,htest,hN⟩,_,rates,e,h,hg⟩,hM⟩,hj⟩
  refine ⟨r,C,θ,K,M,hM₀,hθ,hθ',hδ,hK,hM,?_⟩
  intro ε he E
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    ((power_window hu he (Gauge.site_power_uniform h hb hu d he) hg).and
      ((closed_power_regular W φ m J R hb hu he).and (hN.and (htest E))))
  filter_upwards [hlaw,eventually_ge_atTop N₀,eventually_ge_atTop (64:ℝ)] with Z hz hm h₆₄
  intro N hn
  have hn' := h₆₄.trans hn.1
  have hp : 0 < N := by linarith only [hn']
  obtain ⟨hw,hreg,⟨_,hdec,hmean,_,_,href,hs,_⟩,ht⟩ := hN₀ N (hm.trans hn.1)
  have hl := hz N hn
  refine ⟨hreg,hw,hdec,(hdec.damped_points hp ht hmean hl href).power hw,?_⟩
  intro n ha hstrip
  refine ⟨hdec.exact_detector ha hstrip,hdec.detector_regular ht hp ha hstrip,?_⟩
  intro ι _ k f hk hf
  obtain ⟨v,hv⟩ := hdec.detectors ht hp hj (show 0 < 1 / Real.sqrt (2*N) by positivity)
    ha hstrip k f hk hf
  have hh := detector_estimates hmean hs hl href hK (by linarith only [hu]) hn' ha hstrip v
  have hv' : PowerTrack W φ m B J R N (1/Real.sqrt (2*N)) ε n
      (dampedRules W φ m B J R C r) v := ReferenceTrack.power hh.reference hw
  exact ⟨v,hv,hh,hv',hv'.closed hreg hw hp⟩

end Critical.Shield.Method.Vary
