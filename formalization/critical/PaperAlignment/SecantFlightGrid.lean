import PaperAlignment.SecantFlightLaw
import PaperAlignment.SecantFlightClose
import PaperAlignment.CommonSegmentReads
import PaperAlignment.CommonSegmentRates

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFlightGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem shot_safe_segment {f : State} (h : v.Shot y) (hi : Inside L f)
    (ha : ‖kinetic f‖ ≤ β/1024) (hm : ‖m₀‖ ≤ β/1024) :
    Meter.SegmentSafe (v.gridPhase (v.grid.firstFace y) f) (radiusTime y) (kinetic f)
      m₀ (radiusTime y/(β/2)) := by
  intro r hr
  let a := kinetic f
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
  have he : RealAxis.HeatSymbol.time (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [← he]
  exact (h.gap_prefix v hi ha hc).origin

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem flight_response {M E I : ℝ} (N : ℝ)
    (hg : Meter.Regular (v.chartStage (v.grid.firstFace y) ∘ secantPath p z c k i)
      (radiusTime y) (chordAnchor p z k i) M I E)
    (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : Meter.SegmentSafe ((v.chartStage (v.grid.firstFace y) ∘ secantPath p z c k i) r)
      (radiusTime y) (chordAnchor p z k i) m₀ (radiusTime y/(β/2))) :
    let a := chordAnchor p z k i
    let j := v.grid.firstFace y
    let f := secantPath p z c k i
    let t := radiusTime y
    let Q := Meter.pulse (v.gridPhase j ∘ f) t a r
    let d := v.gridPhase j (f r)
    N • Meter.tangent (Meter.reading law₀ N t d m₀) (Meter.measuredShift law₀ N t a d Q m₀) =
      (v.stripTable y p z c k i r).response μ₀ N a m₀ := by
  intro a j f t Q d
  have he := (v.curve_restored j f).response_law (N:=N) (v.curve_full j f)
    (v.segment_tape_law j) (v.chart_surjective j) hg hr hs
  obtain ⟨h₁,h₂⟩ := v.strip_terminal_data p z y c k i
  simp only [Meter.Table.response,stripTable,h₁,h₂]
  exact he

end Gauge
end Critical.Shield.Method.Vary
