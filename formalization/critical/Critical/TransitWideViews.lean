import Critical.TransitGateSight
import Critical.TransitEndSensor

/-! Add all the fixed-radius mean observations to one list of
sensors. The entry and exit lengths may be nonintegral. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideWideViewsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (Sensors NearLip LocalRay direction stateBox)
variable {n : ℕ} {w : ℝ × State × State}

def WideViews (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N V : ℝ) (n : ℕ)
    (b : Sensors State) : Sensors State where
  ι := b.ι ⊕ (Σ _L : ℝ, Σ A : ℝ, Gauge W φ m B A)
  X := Sum.elim b.X (fun _ => ℝ)
  metric := fun i => match i with
    | .inl j => b.metric j
    | .inr _ => inferInstanceAs (PseudoMetricSpace ℝ)
  read := fun i => match i with
    | .inl j => b.read j
    | .inr ⟨L,_,g⟩ => g.view (-β*L)
  use := Sum.elim b.use (fun p => {w | ⌊p.2.1⌋₊ = n ∧ N ≤ p.2.1 ∧ p.2.1 ≤ -w.1 ∧
    -w.1 ≤ 2*N ∧ p.1 ≤ 8/3*N ∧ Site W φ m B J R (max N (n:ℝ)) p.1 n w})
  rate := Sum.elim b.rate (fun _ => V)
  allowed := b.allowed
  convex := b.convex

def WideDirections (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N V : ℝ) (n : ℕ)
    (w : ℝ × State × State) (d : State) : Prop :=
    ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 →
      -w.1 ≤ 2*N → L ≤ 8/3*N → Site W φ m B J R (max N (n:ℝ)) L n w → LocalRay (g.view (-β*L)) w (direction d) V

theorem wide_good {V : ℝ} {d : State} {b : Sensors State} :
    d ∈ (WideViews W φ m B J R N V n b).good w ↔
    d ∈ b.good w ∧
    WideDirections W φ m B J R N V n w d := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 (.inl i) hi⟩,
      fun {L A} g hn h₀ h₁ hu hl hs => h.2 (.inr ⟨L,A,g⟩) ⟨hn,h₀,h₁,hu,hl,hs⟩⟩
  rintro ⟨hb,h⟩
  refine ⟨hb.1,?_⟩
  rintro (i|⟨L,A,g⟩) hi
  · exact hb.2 i hi
  exact h g hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2

def observeWide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (r : Rules) : Rules :=
  { r with
    domain := fun _ n => stateBox n
    tests := fun N n => WideViews W φ m B J R N (cost r N) n (r.tests N n) }

def observeBoth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) (r : Rules) : Rules :=
  observeWide W φ m.half B J R (observeWide W φ m.half.half B J R r)

theorem wide_sight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, (∀ n, stateBox n ⊆ r.domain N n) →
      (∀ n w d, d ∈ (r.tests N n).good w → WideDirections W φ m.half B J R N (cost r N) n w d) →
      GateSight W φ m B J R N r := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (meter_regular W φ m.half B J R)
  filter_upwards [eventually_ge_atTop T] with N hN r hdom hdir n A g he ha w hw hu M hM hs
  rw [show -β*M = -(β/2)*(2*M) by ring]
  have h₀ : max N (n:ℝ) ≤ A := max_le ha (he ▸ Nat.floor_le g.pos.le)
  exact ⟨ht _ (hN.trans (le_max_left _ _)) g he h₀ w hw hs,hdom _ hs.range,
    fun d hd => hdir _ _ _ hd g he ha hw hu (by linarith only [hM]) hs⟩

end Critical.Shield.Method.Vary
