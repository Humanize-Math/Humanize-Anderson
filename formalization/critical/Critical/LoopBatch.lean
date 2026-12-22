import Critical.LoopTests
import Critical.ResetResults
import Critical.SpatialRead
import Critical.AlarmAlignGrid

/-! The integer comparisons and finite parts in the construction
of the physical path use the same local sparsity and two-point
measurements. All starting masses and all canonical meshes are
covered at once. -/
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

open Reset (IncomingFacts)

theorem Batch.direct (b : MassBox φ) (hb : 2*β ≤ 1) (hr : 40 ≤ b.B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (ha : 6*b.B ≤ rates.height φ β J)
    (hs : Spatial.Scarce W φ m B J (rates.height φ β J)) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 → r.c ≤ β/60 →
      (∀ᶠ N in atTop, Gain W φ m B J b.B (rates.height φ β J) N r) →
      (∀ᶠ N in atTop, ObservesMean W φ m B J b.B N r) →
      (∀ᶠ N in atTop, LowerTests W φ m B J b.B N r) →
      ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k, ∀ u A (f : ∀ i, Option (Launch W i b)),
        p.SignalTests u J A f := by
  obtain ⟨K₀,h₀⟩ := lower_tests (W := W) (m := m) (B := B) (J := J) (R := b.B)
    φ (by linarith only [hb])
  refine ⟨K₀,?_⟩
  intro r hk hd hc hv ho hp
  apply Batch.measured b hb hr hc hg hj hm ho
  · apply Reset.incoming rates (by linarith only [hr]) ha hg _ hs.physical hs.fixed
    filter_upwards [hv] with N hn
    intro g x hx
    exact (hn.inward g le_rfl hx).reliable
  filter_upwards [h₀,hp] with N h h'
  exact h r hk hd h'

theorem Batch.produce (b : MassBox φ) (hb : 2*β ≤ 1) (hr : 40 ≤ b.B)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hj : b.M < J) (hm : massPrice φ B b.B < J)
    (ha : 6*b.B ≤ rates.height φ β J)
    (hs : Spatial.Scarce W φ m B J (rates.height φ β J)) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 → r.c ≤ β/60 →
      (∀ᶠ N in atTop, r.Local N) →
      (∀ᶠ N in atTop, Gain W φ m B J b.B (rates.height φ β J) N r) →
      (∀ᶠ N in atTop, ObservesMean W φ m B J b.B N r) →
      (∀ᶠ N in atTop, LowerTests W φ m B J b.B N r) →
      ∀ᶠ k in atTop, ∃ p : Batch W φ m B r k, p.Standard ∧
        ∀ u A (f : ∀ i, Option (Launch W i b)), p.SignalTests u J A f := by
  obtain ⟨K₀,h₀⟩ := Batch.direct b hb hr hg hj hm ha hs
  refine ⟨K₀,?_⟩
  intro r hk hd hc hl hv ho hp
  filter_upwards [Batch.generate r hl hg,h₀ r hk hd hc hv ho hp] with k h h'
  obtain ⟨p⟩ := h
  exact ⟨p.canonical,p.canonical_standard,h' _⟩

end Critical.Shield.Method.Vary
