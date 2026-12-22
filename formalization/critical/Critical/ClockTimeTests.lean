import Critical.ClockTimeCrossing
import Critical.ClockPhysicalMatrix

/-! The clock and the ten upper triangular entries can be
tracked using separate instruments on each integer strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


structure InstrumentTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop where
  scalar : Nonempty (Instrument W φ m B J R N r 1
    (fun {_} g x j => g.observedClock x j (-N/100)))
  entries : ∀ i l : Fin 4, i ≤ l → Nonempty (Instrument W φ m B J R N r N
    (fun {_} g x j => g.observedMatrix x j (-N/100) i l))
  shift : ∀ {M L : ℝ} (g : Gauge W φ m B M) {x : State},
    N ≤ M → M ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J M x →
    Through (g.sample x) P (-β*L) R →
    ∀ j < (g.sample x).r.k, -N/100 ∈ (g.sample x).r.arc j →
      ∀ i l, |TwoLoop.Physical.diff (g.observedMean x j (-N/100)) i l| ≤ (r.K/N)/2

theorem InstrumentTests.faces (h : InstrumentTests W φ m B J R N r)
    (e : Tube W φ m B J R N) (hB : 0 < B) (hβ : β ≤ 1/100000000) :
    FaceTests W φ m B J R N r := by
  intro L hl hu p hp s x u hx U j hj t ha _ hz z v hv i hi hi' k hk hk'
  obtain ⟨hn,hL⟩ := Trajectory.StripChain.sizes hj ha
  have h₁ := h.shift s (hn.trans hL) le_rfl hu hx.valid hx.cap i hi hi'
  have h₂ := h.shift v hn hL hu hz hv k hk hk'
  have hn' := (e.gauges N le_rfl).some.pos
  have hk'₀ : 0 < r.K := zero_lt_one.trans_le r.basic.1
  have cost {d : ℝ} (hd : 0 < d) : 0 ≤ sensitivity r.K N r.δ d := by
    unfold sensitivity
    positivity
  refine ⟨(h.scalar.some.sampled e hp hB hβ hu hx.toCheckAt zero_lt_one hj ha
    v hz hv hi hi' hk hk').charged (cost zero_lt_one),s.observedMatrix x i (-N/100),v.observedMatrix z k (-N/100),?_⟩
  intro a b hab
  exact ⟨Gauge.matrix_response h₁ a b,Gauge.matrix_response h₂ a b,
    ((h.entries a b hab).some.sampled e hp hB hβ hu hx.toCheckAt
      (e.gauges N le_rfl).some.pos hj ha v hz hv hi hi' hk hk').charged (cost hn')⟩

end Critical.Shield.Method.Vary
