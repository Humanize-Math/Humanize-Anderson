import PaperAlignment.SpeedAnchor
import PaperAlignment.CommonEndpointScalar
import PaperAlignment.CommonEndpointClock

/-! The selected field preserves the original reference estimates on the
physical set and realizes the actual mean of the damped resolvent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open RealAxis (Controlled)

theorem Gauge.PatchTests.detector_track (h : Gauge.PatchTests W φ m B J R N r)
    {C : ℝ} (v : PaperField (dampedRules W φ m B J R C r) N n η) :
    ReferenceTrack W φ m B J R N η n (dampedRules W φ m B J R C r) v := by
  intro A s he ha L x₀ S
  let Y := fieldCost 1280 N (1/24000)
  have hy : 0 ≤ Y := by unfold Y fieldCost;positivity
  have hd (p : StripPoint) (hp : S p) : PaperField.Region (dampedRules W φ m B J R C r) N n η p :=
    ⟨hp.1.1.1.damped,hp.1.1.2⟩
  have ht (p : StripPoint) (hp : S p) (a : State) (hx : a ∈ (r.tests N n).good (fromPaper p)) :
      s.LocalReadings N (fromPaper p) (direction a) x₀ Y := by
    obtain ⟨⟨⟨hs,_⟩,hl,hu⟩,hk,hc,hG,hb⟩ := hp
    exact h.kinetic s he ha (by simpa [fromPaper] using hl) (by simpa [fromPaper] using hu)
      hs a hx hk hc hG hb
  have hl (p : StripPoint) (hp : S p) : ∃ a : State,
      s.LocalReadings N (fromPaper p) (direction a) x₀ Y := by
    obtain ⟨hw,hh,hq⟩ := hd p hp
    obtain ⟨a,hx,_⟩ := v.match_direction hw hh hq
    exact ⟨a,ht p hp a hx⟩
  constructor
  · exact v.controls hy hd (fun p hp => (hl p hp).choose_spec.1.1)
      (fun p hp a hx => (ht p hp a hx).1.2)
  intro i j
  exact v.controls hy hd (fun p hp => ((hl p hp).choose_spec.2 i j).1)
    (fun p hp a hx => ((ht p hp a hx).2 i j).2)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def DetectorExact (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) : Prop :=
  let A := max N (n:ℝ)
  ∀ w ∈ dampedDomain W φ m B J R N n,
    ∃ (s : Gauge W φ m B A) (p : s.Shot (-Critical.Budget.a*A)) (h : s.Room w),
      ∀ σ > 0, ∀ f : UnitTorusL2,
        Gauge.stripDetector W φ m B A σ f w = Trajectory.FirstContact.M (Seed.product P)
          (fun z => ⟪f,(h.seen p.bound p.arc).atDamping σ z f⟫_ℂ)

theorem DecayOnStrip.exact_detector (hd : DecayOnStrip W φ m B J R N C θ M r)
    (ha : activeStrip N n) (hl : N < (n:ℝ)+1) :
    DetectorExact W φ m B J R N n := by
  intro w hw
  obtain ⟨s,d,_⟩ := hd n ha w (dampedDomain_box hw) ⟨hl,dampedDomain_near hw⟩
  let p := s.endShot d.fit d.small
  exact ⟨s,p,d.room.self_of_nhds,
    fun _ hσ f => Gauge.stripDetector_formula p hσ f d.room.self_of_nhds⟩

structure DetectorEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R α C θ K Z N : ℝ)
    (n : ℕ) (r : Rules) (v : PaperField (dampedRules W φ m B J R C r)
      N n (1/Real.sqrt (2*N))) : Prop where
  speeds : ∀ L p, PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n p →
    let q := p.2.1.2.1
    let s₀ := Tangent.Radii.radius N (max N (n:ℝ)) θ 0
    |(v.velocity p).2.1 + Gauge.leading p.2.2*q^2| ≤
      (Tangent.cost C+37)*q^2*N^(-1/200:ℝ) ∧
    ‖kinetic (v.velocity p)‖ ≤ (184*(1+C)+1)*q*N^(-1/200:ℝ) ∧
    s₀^2 * |(v.velocity p).1| ≤ 2*N
  mean : ∀ {A} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L,
    v.Controls (fun p => PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n p ∧ A ≤ p.1)
      (s.view (-β*L)) (cost r N)
  laws : ∀ L, (4/3)*N ≤ L → L ≤ 2*N →
    ∃ F : (Fourier → ℝ) → StripPoint → ℝ,
      (∀ w, Site W φ m B J R N L n w → ∃ h : RealAxis.Anchor φ (Seed.copy W 0),
        h.law = stateLaw W φ (-w.1) w.2.1 ∧ h.sized Z K α ∧
          ∀ f, Controlled Z f → h.average f = F f w) ∧
      ∀ f, Controlled Z f → v.Controls
        (PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n) (F f) (K * Real.exp (-5*α*Z))
  reference : ReferenceTrack W φ m B J R N (1/Real.sqrt (2*N)) n
    (dampedRules W φ m B J R C r) v

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem detector_estimates (h : ObservesMean W φ m B J R N r)
    (hs : GoodSpeeds W φ m B J R N C θ r)
    (hl : LawRays W φ m B J R N Z K α r)
    (href : Gauge.PatchTests W φ m B J R N r)
    (hK : 0 ≤ K) (hb : β ≤ 1) (hn : 64 ≤ N) (ha : activeStrip N n) (ht : N < (n:ℝ)+1)
    (v : PaperField (dampedRules W φ m B J R C r) N n (1/Real.sqrt (2*N))) :
    DetectorEstimates W φ m B J R α C θ K Z N n r v := by
  have hs' : GoodSpeeds W φ m B J R N C θ (dampedRules W φ m B J R C r) := hs
  refine ⟨fun _ _ hp => hs'.anchor v ht hp hp.1.damped hb hn,?_,?_,href.detector_track v⟩
  · intro A s he ha L
    obtain ⟨b,hb⟩ := h.instruments n
    have hc : 0 < r.K := lt_of_lt_of_le (by norm_num) r.size
    apply v.controls (by unfold cost; positivity)
    · rintro p ⟨⟨hs,hh,hp⟩,_⟩
      exact ⟨hs.damped,hh,hp⟩
    · rintro p ⟨⟨hs,_⟩,hp⟩
      exact h.regular s he ha _ (by simpa [fromPaper] using hp) hs
    rintro p ⟨⟨hs,_⟩,hp⟩ d hd
    change d ∈ (r.tests N n).good (fromPaper p) at hd
    rw [hb] at hd
    exact (views_good.mp hd).2 s he ha (by simpa [fromPaper] using hp) hs
  intro L hL hL'
  obtain ⟨F,hF⟩ := hl L hL hL' n ha ht
  refine ⟨F,fun _ hw => (hF _ hw).2.1,?_⟩
  intro f hf
  apply v.controls (by positivity)
  · exact fun _ hp => ⟨hp.1.damped,hp.2⟩
  · exact fun _ hp => ((hF _ hp.1).2.2 f hf).1
  exact fun _ hp => ((hF _ hp.1).2.2 f hf).2

end Critical.Shield.Method.Vary
