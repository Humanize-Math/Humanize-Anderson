import PaperAlignment.SecantSchedule

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantValidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


theorem ZeroMassTrack.stopped_regular (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (ha : ‖m₀‖ ≤ β/1024) (j : ℕ) :
    ∃ M J₀ C : ℝ, Meter.Regular (v.stoppedSample y p z c k i j) (v.stopTime y j) m₀ M J₀ C := by
  obtain ⟨hl,ht,h₁⟩ := ho.range j
  exact h.strip_regular w hx hz hs hi hl ht h₁ ha

theorem ZeroMassTrack.table_valid (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Meter.Table.Valid (v.stripTable y p z c k i u) (chordAnchor p z k i) := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  refine ⟨ho.ordered,?_,?_,?_⟩
  · intro j _
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact hr.marked hu
  · intro j _
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact ⟨_,hr.safe _ (Ioo_subset_Icc_self hu)⟩
  intro j hj
  obtain ⟨hl,ht,h₁⟩ := ho.advance hj
  obtain ⟨_,_,_,hr⟩ := h.strip_regular w hx hz hs hi hl ht h₁ ha
  exact ⟨_,(hr.safe u (Ioo_subset_Icc_self hu)).origin⟩

theorem ZeroMassTrack.table_derivatives (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ j : ℕ, ∀ᵐ x ∂μ₀,
      HasDerivAt (fun r => Meter.reaction ((v.stripTable y p z c k i r).d j)
        (v.stopTime y j) (chordAnchor p z k i) x) ((v.stripTable y p z c k i u).P j x) u := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  have he' (j : ℕ) : ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ᵐ x ∂μ₀,
      HasDerivAt (fun r => Meter.reaction ((v.stripTable y p z c k i r).d j)
        (v.stopTime y j) (chordAnchor p z k i) x) ((v.stripTable y p z c k i u).P j x) u := by
    obtain ⟨_,_,_,hr⟩ := h.stopped_regular w hx hz hs hi ho ha j
    exact hr.derivative
  filter_upwards [ae_all_iff.mpr he'] with u hu ht j
  exact hu j ht

end Gauge
end Critical.Shield.Method.Vary
