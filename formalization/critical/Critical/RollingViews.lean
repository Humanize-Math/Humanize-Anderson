import Critical.RollingSite
import Critical.StripSingleton

/-! Add all the fixed-radius mean observations to one list of
sensors. The entry and exit lengths may be nonintegral. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Views (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
    Site W φ m B J R N p.1 n w})
  rate := Sum.elim b.rate (fun _ => V)
  allowed := b.allowed
  convex := b.convex

theorem views_good {V : ℝ} {d : State} {b : Sensors State} :
    d ∈ (Views W φ m B J R N V n b).good w ↔
    d ∈ b.good w ∧
    ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 →
      Site W φ m B J R N L n w → LocalRay (g.view (-β*L)) w (direction d) V := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 (.inl i) hi⟩,
      fun {L A} g hn h₀ h₁ hs => h.2 (.inr ⟨L,A,g⟩) ⟨hn,h₀,h₁,hs⟩⟩
  rintro ⟨hb,h⟩
  refine ⟨hb.1,?_⟩
  rintro (i|⟨L,A,g⟩) hi
  · exact hb.2 i hi
  exact h g hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

structure ObservesMean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop where
  covers : ∀ n, stateBox n ⊆ r.domain N n
  instruments : ∀ n, ∃ b, r.tests N n = Views W φ m B J R N (cost r N) n b
  regular : ∀ {n : ℕ} {L A : ℝ}, ∀ g : Gauge W φ m B A, ⌊A⌋₊ = n → N ≤ A → ∀ w : ℝ × State × State,
    A ≤ -w.1 → Site W φ m B J R N L n w → NearLip (g.view (-β*L)) w

end Critical.Shield.Method.Vary
