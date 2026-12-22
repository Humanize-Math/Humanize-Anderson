import PaperAlignment.CommonEndpointRates
import PaperAlignment.CommonEndpointUniform

/-! The fixed-test version of the damped field lemma. Write the height
and all the variation bounds directly in terms of n. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def SingleDetector (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N η : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η) (f : UnitTorusL2) : Prop :=
  let F := Gauge.stripDetector W φ m B (max N (n:ℝ)) (((n:ℝ)^70)⁻¹) f
  (∀ p, (∃ L, PaperSite W φ m B J R N L η n p) →
    Filter.limsup (fun h : ℝ => dist (F (fromPaper (p+h • direction (v.velocity p))))
      (F (fromPaper p)) / |h|) (𝓝[≠] 0) ≤ Real.exp (-(n:ℝ)/200)) ∧
  ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → StripPoint,
    (∀ t ∈ Icc a b, ∃ L, PaperSite W φ m B J R N L η n (γ t)) →
    (∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t) →
    ContinuousOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ∧
    eVariationOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ≤ ENNReal.ofReal
      (Real.exp (-(n:ℝ)/200)*(b-a))

theorem DetectorTrack.single {f : UnitTorusL2}
    {v : PaperField (dampedRules W φ m B J R C r) N n η}
    (hd : DetectorTrack W φ m B N η n (dampedRules W φ m B J R C r) v
      (fun _ : Unit => (n:ℝ)) (fun _ => f))
    (hreg : DetectorRegular W φ m B J R N E n) (hn : 64 ≤ N)
    (ha : activeStrip N n) (hf : ‖f‖ ≤ E) :
    SingleDetector W φ m B J R N η n (dampedRules W φ m B J R C r) v f := by
  have hk : (n:ℝ) ∈ Icc 1 (4*max N (n:ℝ)) := by
    constructor <;> linarith only [hn,ha.1,le_max_right N (n:ℝ)]
  have he : Real.exp (-(max N (n:ℝ))/200) ≤ Real.exp (-(n:ℝ)/200) :=
    Real.exp_le_exp.mpr (by linarith only [le_max_right N (n:ℝ)])
  have hu {p} (hp : ∃ L, PaperSite W φ m B J R N L η n p) :
      PaperField.Region (dampedRules W φ m B J R C r) N n η p := by
    obtain ⟨_,h⟩ := hp
    exact ⟨h.1.damped,h.2⟩
  constructor
  · exact fun p hp => ((hd ()).1 p (hu hp)).trans he
  intro a b hab γ hγ h
  obtain ⟨hc,ht⟩ := hd.closed hreg (fun _ => hk) (fun _ => hf)
    (fun t hz => hu (hγ t hz)) h ()
  exact ⟨hc,ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he
    (sub_nonneg.mpr hab)))⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

def SingleDetectorFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K : ℝ), 0 < θ ∧ θ ≤ 1/5000 ∧
    0 ≤ K ∧ Gauge.MeasuredClocks W φ m B J R ∧
    ∀ ε > (0:ℝ), ∀ E : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      DetectorExact W φ m B J R N n ∧
      ∀ f : UnitTorusL2, ‖f‖ ≤ E →
      let u := dampedRules W φ m B J R C r
      let η := 1/Real.sqrt (2*N)
      ∃ v : PaperField u N n η, SingleDetector W φ m B J R N η n u v f ∧
        (∀ p, ‖kinetic (v.velocity p)‖ ≤ (u.K*4^(1+1/200:ℝ))*(n:ℝ)^(-1-1/200:ℝ)) ∧
        DetectorEstimates W φ m B J R α C θ K Z N n r v ∧
        ClosedPowerTrack W φ m B J R N η ε n u v

theorem DetectorFields.single (hd : DetectorFields W φ m B α) :
    SingleDetectorFields W φ m B α := by
  refine hd.mono fun R hR => hR.mono ?_
  rintro J ⟨r,C,θ,K,_,_,ht,ht',_,hk,hc,h⟩
  refine ⟨r,C,θ,K,ht,ht',hk,hc,?_⟩
  intro ε he E
  filter_upwards [h ε he E,eventually_ge_atTop (64:ℝ)] with Z hz hZ
  intro N hN n ha hl
  have hn := hZ.trans hN.1
  obtain ⟨hex,hreg,hh⟩ := (hz N hN).2.2.2.2 n ha hl
  refine ⟨hex,?_⟩
  intro f hf
  have h₀ : (n:ℝ) ∈ Icc 1 (4*max N (n:ℝ)) := by
    constructor <;> linarith only [hn,ha.1,le_max_right N (n:ℝ)]
  obtain ⟨v,hv,hs,_,hcl⟩ := hh Unit (fun _ => n) (fun _ => f) (fun _ => h₀) (fun _ => hf)
  exact ⟨v,DetectorTrack.single hv hreg hn ha hf,
    detector_global_speed v ha hn,hs,hcl⟩

end Critical.Shield.Method.Vary
