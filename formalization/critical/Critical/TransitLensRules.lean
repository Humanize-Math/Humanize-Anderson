import Critical.TransitLensRegular
import Critical.MeterRules

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLensRulesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


open Trajectory (Sensors compact_stateBox velocities)
open Trajectory.Chart (moveCost)
variable {n : ℕ} {w : Input}

def Tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (b : Sensors State) : Sensors State where
  ι := b.ι ⊕ (ℝ × ℝ × Gauge W φ m B (max N (n:ℝ)) × (Fourier → ℝ))
  X := Sum.elim b.X (fun _ => ℝ)
  metric := fun i => match i with
    | .inl j => b.metric j
    | .inr _ => inferInstanceAs (PseudoMetricSpace ℝ)
  read := fun i => match i with
    | .inl j => b.read j
    | .inr ⟨Z,_,g,f⟩ => g.test Z f
  use := Sum.elim b.use (fun p => {w |
    N ∈ Icc p.1 (2*p.1) ∧ (4/3)*N ≤ p.2.1 ∧ N < (n:ℝ)+1 ∧
    Site W φ m B J R N p.2.1 n w ∧ Controlled p.1 p.2.2.2})
  rate := Sum.elim b.rate (fun p => C * Real.exp (-5*α*p.1))
  allowed := b.allowed
  convex := b.convex

def Tracks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (w : Input) (d : State) : Prop :=
  ∀ {Z L : ℝ}, N ∈ Icc Z (2*Z) → (4/3)*N ≤ L → N < (n:ℝ)+1 →
    Site W φ m B J R N L n w → ∀ g : Gauge W φ m B (max N (n:ℝ)),
    ∀ f, Controlled Z f → LocalRay (g.test Z f) w (direction d) (C * Real.exp (-5*α*Z))

theorem tests_good {d : State} {b : Sensors State} :
    d ∈ (Tests W φ m B J R N C α n b).good w ↔
    d ∈ b.good w ∧ Tracks W φ m B J R N C α n w d := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 (.inl i) hi⟩,
      fun {Z L} hZ hL hn hs g f hf => h.2 (.inr ⟨Z,L,g,f⟩) ⟨hZ,hL,hn,hs,hf⟩⟩
  rintro ⟨hb,h⟩
  refine ⟨hb.1,?_⟩
  rintro (i|⟨Z,L,g,f⟩) hi
  · exact hb.2 i hi
  exact h hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 g f hi.2.2.2.2

def observeTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C α : ℝ) (r : Rules) : Rules :=
  { r with
    domain := fun _ n => stateBox n
    tests := fun N n => Tests W φ m B J R N C α n (r.tests N n) }

theorem observeTests_local : (observeTests W φ m B J R C α r).Local N ↔
    ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
      ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
        d ∈ (r.tests N n).good u ∧ Tracks W φ m B J R N C α n u d := by
  constructor
  · intro h n hn w hw
    obtain ⟨d,hd,hg⟩ := (h n hn).2 w hw
    exact ⟨d,hd,hg.mono fun _ h' => tests_good.mp h'⟩
  intro h n hn
  refine ⟨compact_stateBox n,?_⟩
  intro w hw
  obtain ⟨d,hd,hg⟩ := h n hn w hw
  exact ⟨d,hd,hg.mono fun _ h' => tests_good.mpr h'⟩

theorem face_rays (hb : β ≤ 1/100000000)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) (J R C α : ℝ) (r : Rules) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      FaceRays W φ m B J R N Z C α (observe W φ m B J R
        (observe W φ m.half B J R (observeTests W φ m B J R C α r))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hg
  filter_upwards [test_regular W φ m B J R hb,eventually_ge_atTop T] with Z hz ht N hN
  intro L hl _ n _ hn
  obtain ⟨g⟩ := hT (max N (n:ℝ)) ((ht.trans hN.1).trans (le_max_left _ _))
  refine ⟨g,?_⟩
  intro w hw
  refine ⟨hw.range,?_⟩
  intro f hf
  have he : ⌊max N (n:ℝ)⌋₊ = n :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans (le_max_right _ _))).mpr
      ⟨le_max_right _ _,max_lt hn (by linarith)⟩
  have ha : max N (n:ℝ) ≤ -w.1 :=
    max_le hw.bottom (by linarith only [hw.range.1.2])
  refine ⟨hz N hN g he (le_max_left _ _) w ha hw f hf,?_⟩
  intro d hd
  exact (tests_good.mp (views_good.mp (views_good.mp hd).1).1).2 hN hl hn hw g f hf

end Critical.Shield.Method.Vary
