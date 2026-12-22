import PaperAlignment.SecantValid
import PaperAlignment.SecantOrbit
import PaperAlignment.CommonSegmentConnected

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def stripRaw (v : Gauge W φ m B L) (y N : ℝ) (p z : State) (c : ℝ → ℝ)
    (k i j : ℕ) (b : Coordinates.Kinetic) (u : ℝ) :=
  Meter.reading μ₀ N (v.stopTime y j) (v.stoppedSample y p z c k i j u) b

theorem ZeroMassTrack.strip_raw_derivative (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) (N : ℝ) :
    ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 → ∀ j : ℕ,
      let a := chordAnchor p z k i
      let g := v.stripTable y p z c k i u
      HasDerivAt (v.stripRaw y N p z c k i j m₀)
        (Meter.measuredShift μ₀ N (g.t j) a (g.d j) (g.P j) m₀) u := by
  have he := Chord.safe_ends hx hz v.pos
  have ha := (chord_node he hi).trans (w.region.range.small.trans hs)
  filter_upwards [h.table_derivatives w hx hz hs hi ho] with u hu hr j
  obtain ⟨_,_,_,hc⟩ := h.stopped_regular w hx hz hs hi ho ha j
  obtain ⟨_,_,_,hb⟩ := h.stopped_regular w hx hz hs hi ho hm j
  obtain ⟨_,ht⟩ := hb.track
  refine ht.differentiate_fixed (hc.marked hr) hr ?_ (hu hr j)
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s h₀ x
  exact ((hc.safe _ h₀).origin.solve x).1

theorem ZeroMassTrack.strip_segment (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hs : 1/Real.sqrt L ≤ β/1024) (hi : i < k) (ho : v.Observation y)
    (hm : ‖m₀‖ ≤ β/1024) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    let a := chordAnchor p z k i
    let g := v.stripTable y p z c k i u
    Meter.SegmentSafe (g.d j) (g.t j) a m₀ (g.t j/(β/2)) := by
  intro a g r hr
  have he := Chord.safe_ends hx hz v.pos
  have ha : ‖a‖ ≤ β/1024 := (chord_node he hi).trans (w.region.range.small.trans hs)
  have hc : ‖Meter.segmentAt a m₀ r‖ ≤ β/1024 := by
    have hh : Meter.segmentAt a m₀ r = (1-r) • a + r • m₀ := by
      rw [Meter.segmentAt,smul_sub,sub_smul,sub_smul,one_smul,one_smul]
      abel
    rw [hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2))
      (mul_le_mul_of_nonneg_left hm hr.1)).trans_eq (by ring)
  obtain ⟨hl,ht,h₁⟩ := ho.range j
  have hx' := (h.2 _ (segment_mem hi (Ioo_subset_Icc_self hu))).2.1
  have hg := hx'.small.trans hs
  exact (v.chart_gap hl ht h₁ (v.room_end hx'.toInside hg) hg hc).origin

end Gauge
end Critical.Shield.Method.Vary
