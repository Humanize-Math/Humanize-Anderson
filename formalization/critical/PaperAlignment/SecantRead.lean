import PaperAlignment.SecantRegular
import PaperAlignment.SecantDomain

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {c : ℝ → ℝ} {i k : ℕ}

def lineRead (v : Gauge W φ m B L) (N : ℝ) (b p z : State) (c : ℝ → ℝ) (k i : ℕ) :=
  v.normalizedReadout N b ∘ atChord p z c ∘ segmentAt k i

theorem ZeroMassTrack.regular (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hp : ‖kinetic b-kinetic p‖ ≤ N^(-ε)) (hq : ‖kinetic b-kinetic z‖ ≤ N^(-ε))
    (hr : ∃ E : ℝ≥0, LipschitzOnWith E (v.normalizedReadout N b) (v.ReadingDomain N J R ε b))
    (hi : i < k) :
    ∃ E : ℝ≥0, LipschitzOnWith E (v.lineRead N b p z c k i) (Icc 0 1) := by
  obtain ⟨E,hE⟩ := hr
  obtain ⟨C,hC⟩ := h.lip w hx hz
  have hs : LipschitzOnWith 1 (segmentAt k i) (Icc 0 1) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro u _ t _
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    exact segment_lip (Nat.zero_lt_of_lt hi) _ _ _
  exact ⟨_,(hE.comp hC (h.into hp hq)).comp hs (segment_mem hi)⟩

def ChordJets (v : Gauge W φ m B L) (J R T : ℝ) (p z b : State) (N K δ d ξ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let f := v.lineRead N b p z c k i
      let y := GridLine.part k*(clock z-clock p)
      let Q := GridLine.part k • (kinetic z-kinetic p)
      (∀ t ∈ Icc (0:ℝ) 1, ‖Chord.mat p z (segmentAt k i t)-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
        Meter.VerifiedFlow μ₀ a (kinetic b) (deriv f t) y Q N (Secant.weight N y Q) K δ d ξ

end Gauge
end Critical.Shield.Method.Vary
