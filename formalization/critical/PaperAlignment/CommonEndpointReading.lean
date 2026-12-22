import PaperAlignment.CommonEndpointJoint

/-! Relative continuity for all damped readings. The extension to the ends
uses one-sided time derivatives and the same exponential constant. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def DetectorRegular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N E : ℝ) (n : ℕ) : Prop :=
  let A := max N (n:ℝ)
  ∀ k ∈ Icc 1 (4*A), ∀ f : UnitTorusL2, ‖f‖ ≤ E →
    ∀ w ∈ dampedDomain W φ m B J R N n,
      NearLip (Gauge.stripDetector W φ m B A ((k ^ 70)⁻¹) f) w

theorem DecayOnStrip.detector_regular (hd : DecayOnStrip W φ m B J R N C θ M r)
    (ht : DetectorInputs W φ m B J R N C E)
    (hn : 0 < N) (ha : activeStrip N n) (hl : N < (n:ℝ)+1) :
    DetectorRegular W φ m B J R N E n := by
  intro k hk f hf w hw
  have hm := dampedDomain_near hw
  have hc : ActiveCenter W φ m B J R N n w := ⟨hl,hm⟩
  have hfloor := (hm.floor_eq hn).resolve_right (ne_of_lt hl)
  obtain ⟨s,d,v,hv,_⟩ := hd n ha w (dampedDomain_box hw) hc
  have hσ : 0 < ((k ^ 70)⁻¹) := by
    have := zero_lt_one.trans_le hk.1
    positivity
  have hh := ht d hc hfloor rfl v hv k hk.1 hk.2 f hf
  rw [Gauge.stripDetector_eq (s.endShot d.fit d.small) hσ]
  exact hh.1

variable {ι : Type} [Finite ι] {k : ι → ℝ} {f : ι → UnitTorusL2}
variable {v₁ : PaperField (dampedRules W φ m B J R C r) N n η}

omit [StandardBorelSpace Ω] [Nonempty Ω] [Finite ι] in
theorem DetectorTrack.closed
    (hd : DetectorTrack W φ m B N η n (dampedRules W φ m B J R C r) v₁ k f)
    (hreg : DetectorRegular W φ m B J R N E n)
    (hk : ∀ i, k i ∈ Icc 1 (4 * max N (n:ℝ))) (hf : ∀ i, ‖f i‖ ≤ E)
    (hγ : ∀ t ∈ Icc a b, PaperField.Region (dampedRules W φ m B J R C r) N n η (γ t))
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt γ (direction (v₁.velocity (γ t))) (Icc a b) t)
    (i : ι) :
    let A := max N (n:ℝ)
    let F := Gauge.stripDetector W φ m B A ((k i ^ 70)⁻¹) (f i) ∘ (fromPaper ∘ γ)
    ContinuousOn F (Icc a b) ∧
      eVariationOn F (Icc a b) ≤ ENNReal.ofReal (Real.exp (-A/200)*(b-a)) := by
  intro A F
  have hc : ContinuousOn F (Icc a b) := by
    intro t ht
    have hw := (hreg (k i) (hk i) (f i) (hf i) _ (hγ t ht).1).continuousAt
    have hz := (Trajectory.fromPaper_smooth (hγ t ht).2.2).continuousAt
    exact (hw.comp hz).comp_continuousWithinAt (h t ht).continuousWithinAt
  refine ⟨hc,Trajectory.closed_strip_variation (Real.exp_pos _).le (fun _ => hc) ?_⟩
  intro x y hx hy _
  have hi {t} (ht : t ∈ Icc x y) : t ∈ Ioo a b :=
    ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
  apply (hd i).2 γ (fun t ht => hγ t (Ioo_subset_Icc_self (hi ht)))
  intro t ht
  exact (h t (Ioo_subset_Icc_self (hi ht))).hasDerivAt
    (Icc_mem_nhds (hi ht).1 (hi ht).2)

end Critical.Shield.Method.Vary
