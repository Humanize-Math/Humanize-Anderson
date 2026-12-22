import Critical.TransitArcCellInput
import PaperAlignment.SecantSlope
import PaperAlignment.SecantRestored

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure SecantOpening (v : Gauge W φ m B L) (T N J : ℝ) : Prop where
  unmarked : v.SquareWindow T N
  marked : v.MarkWindow T N J
  rates : FirstWindow B (Chord.allowance L) L
  small : 1/Real.sqrt L ≤ β/1024

theorem secant_openings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hJ : 800 < J)
    (hT : T ≤ J) :
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      v.SecantOpening T N J := by
  have ht : Tendsto (fun u : ℝ => 1/Real.sqrt u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (show Tendsto (fun u : ℝ => Real.sqrt u) atTop atTop by
      simp_rw [Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num))
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp
    (((ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/128 by norm_num))).and
      (ht.eventually (ge_mem_nhds Meter.radius_pos))).and
      ((ht.eventually (ge_mem_nhds (by have := q.beta; positivity : 0 < β/1024))).and
        (first_prices B)))
  filter_upwards [first_mark_spread W φ m hB hJ, first_square_spread W φ m hB T,
    eventually_ge_atTop L₀] with N h₁ h₂ hn L v hl hu
  obtain ⟨⟨hs,hd⟩,hc,hp⟩ := h₀ L (hn.trans hl)
  have he := (Chord.allowance_norm v.pos).le
  refine ⟨?_,?_,⟨he.trans hs,he.trans hd,hp⟩,hc⟩
  · intro x a
    exact h₂ (g := v) hl hu
  intro a U b σ r l Q
  exact h₁ (g := v) hl hu hT

theorem SecantOpening.tests (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hw : 0 < arcSize N p z k)
    (hf : v.Line (secantPath p z c k i) r (secantSlope p z k i r))
    (hd : cellMassSpeed L N J (arcSize N p z k/N) (secantPath p z c k i) r)
    {Q : (ℕ → Ω) → UnitTorusOperator}
    (hq : ∀ᵐ u ∂law₀, HasDerivAt (fun t => Meter.reaction
      (v.gridPhase 0 (secantPath p z c k i t)) (v.grid.t 0) (chordAnchor p z k i) u) (Q u) r) :
    v.StartTests (secantPath p z c k i) (chordAnchor p z k i) (secantDirection N p z k)
      (arcSize N p z k/N) r (secantSlope p z k i r) (800/Real.sqrt N) (N^(49/100:ℝ)/N) := by
  have hp := zero_lt_one.trans_le hn
  have e := Chord.safe_ends hx hz v.pos
  have ha := (chord_node e hi).trans (w.region.range.small.trans o.small)
  have hc := secant_slope e w.region.range w.region.small o.rates.small hi hr hp hl hw
  have hm := MarkWindow.normal o.marked hn (div_pos hw hp) ha (secantDirection_bound hp p z k)
    hf hr (fun t ht => ⟨(h.2 _ (segment_mem hi ht)).1,
      (e.matrix_close (segment_mem hi ht)).trans (w.region.range.small.trans o.small)⟩)
    (arcMatrix_derivative hp hw i r) hc hd hq
  have hr' := Ioo_subset_Icc_self hr
  have hu' := segment_mem hi hr'
  have hu₀ := (o.unmarked (hf.domain r hr') (h.2 _ hu').1
    ((e.matrix_close hu').trans (w.region.range.small.trans o.small)) ha).increase (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/100:ℝ) ≤ 49/100)) hp
  have hg := (first_range hp hl hu (hf.domain _ hr')).1
  obtain ⟨h₁,h₂⟩ := o.rates.rare hn hl hu hg hc
  have hh := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 49/100)
  exact ⟨by positivity,by positivity,hg,hc,hu₀.paid hh hp h₁,hm.paid hh hp h₂⟩


end Gauge
end Critical.Shield.Method.Vary
