import PaperAlignment.SecantGridClose
import PaperAlignment.CommonSegmentProfile

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

/-- All velocity and covariance estimates here use the same physical supply
as the measurements and the same stopped grid as the derivative identity. -/
theorem SecantOpening.start (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hn : 1 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t - chordAnchor p z k i‖ ≤ (L^4)⁻¹) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → 0 < arcSize N p z k →
      cellMassSpeed L N J (arcSize N p z k/N) (secantPath p z c k i) r →
      ∀ {d H η : ℝ}, 65 ≤ d → 1280001 ≤ H → η ≤ 1 → arcFee N ≤ η →
        let a := chordAnchor p z k i
        let F := Meter.chordBare N p z k i
        let U := secantDirection N p z k
        let Z := arcSize N p z k
        let g := v.stripTable y p z c k i r
        Meter.Close (F r) (deriv F r) a U ((g.data μ₀ a U Z N).b 0)
          ((g.data μ₀ a U Z N).v 0) Z N d η H := by
  let f := secantPath p z c k i
  have ha := (chord_node (Chord.safe_ends hx hz v.pos) hi).trans (w.region.range.small.trans o.small)
  obtain ⟨M,I,E,h₁,h₂⟩ := h.secant_regular w hx hz o.small hi (Nat.zero_le _) le_rfl
    (le_mul_of_one_le_left (v.grid.pos 0).le (by linarith only [q.setup.pos])) ha
  filter_upwards [h.secant_line w hx hz hi,h₂.derivative (μ:=law₀)]
    with r hf hq hr hw hd d H η hD hH hε he a F U Z g
  have hc := o.grid_close h w hx hz hi hr hn hl hu hw (hf hr) hd
    (hm r (Ioo_subset_Icc_self hr)) hD hH hε he h₂ (h₂.marked hr) (hq hr)
  obtain ⟨hb,hv⟩ := v.chart_profile 0 f h₁ hr U (Z/N)
  dsimp only at hc
  rw [hb,hv] at hc
  have hw₀ : v.stopIndex y 0 = 0 := by simp [stopIndex]
  have he₀ : v.stoppedSample y p z c k i 0 = v.chartStage 0 ∘ f := by
    rw [stoppedSample,hw₀]
    rfl
  change Meter.Close (F r) (deriv F r) a U
    (Meter.primary μ₀ (v.stoppedSample y p z c k i 0 r) (v.stopTime y 0) a)
    (Meter.velocity μ₀ (v.stoppedSample y p z c k i 0 r) (v.stopTime y 0) a U
      (Meter.pulse (v.stoppedSample y p z c k i 0) (v.stopTime y 0) a r) (Z/N)) Z N d η H
  rw [he₀,stopTime,if_pos (Nat.zero_le _)]
  exact hc


end Gauge
end Critical.Shield.Method.Vary
