import PaperAlignment.BlockConstruction
import PaperAlignment.ShortPhysical
import Critical.SpatialAnchors

/-! The strip estimates give the probability bounds for every recorded
mesh. No assertion about a quadratic form appears among the inputs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)

open Alarm Spatial Method.MeanPath Method.Vary

def RecordedStrip {j : ℕ} (p : Record.Point (scale j) L) (B A : ℝ) : Prop :=
  ∀ h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale j) p.i,
    ∀ r : Mesh q.setup (scale j) (micro (L+1) B p.i),
      r.Below (m.track W φ q p r h) (A*p.i.variance) r.k

theorem point_valid :
    ∀ᶠ j in atTop, ∀ {J : ℝ} (p : Record.Point (scale j) L), PointBounds p d.s.β J →
      RecordValid d q p := by
  let t := 10*q.δ/256
  have ht : 0 < t := by unfold t; have := q.pos; positivity
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop ((1/t)^2))] with j hj
  intro J p h
  constructor
  · intro i k
    refine (h.2.2 i k).trans ?_
    have he := Real.le_sqrt_of_sq_le hj
    rw [p.size.length]
    exact (one_div_le_one_div_of_le (by positivity) he).trans_eq (by simp [t])
  · have hx := h.2.1
    rw [p.size.length] at hx
    exact hx

theorem record_bounds (hl : 0 ≤ L) (d₀ : Alarm.Family m) (hh : 103 < m.H)
    (hB : 0 < B) (hd : d.s.β ≤ 10*q.δ) (hδ : q.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (A J : ℝ) :
    ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L),
      Available W φ d q m p B → PointBounds p d.s.β J →
      RecordedStrip W φ d q m p B A →
      RecordValid d q p ∧ RecordBound W φ d q m p B := by
  obtain ⟨l,ht⟩ := (paper_preceding W φ m L (by linarith) d₀ hh hB hδ hu).exists
  obtain ⟨J',hA,hJ⟩ := ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J)).exists
  have hA' : A ≤ (rateAt l).height φ d.s.β J' := by linarith only [hA]
  filter_upwards [scale_tendsto.eventually (ht J'),point_valid (L:=L) d q] with j ht hv
  intro p h hp hs
  have hvalid := hv p hp
  refine ⟨hvalid,?_⟩
  intro hn r i hi
  let a := shortCourse W φ d q m p h r
  have ha := short_admissible W φ d q m p h r hd hp.1 hp.2.2 hvalid
  have hb : withinCap a P (A*p.i.variance) a.r.k :=
    m.below_supply W φ q p r h.layers.1 h.range.grid.fits (principal_of_valid d q p hvalid)
      hd (recordDefect p) _ (Nat.le_succ _) (hs h.layers.1 r)
  have he : BeforeCap P ((rateAt l).height φ d.s.β J') a := by
    intro k hk _ t h
    exact (hb k hk t h).trans_le (mul_le_mul_of_nonneg_right hA' p.i.variance_pos.le)
  exact (ht a p.size.length (mass_mono ha hJ) he i hi).safe

end Critical.Shield.Method
