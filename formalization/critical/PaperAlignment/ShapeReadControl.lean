import Critical.OriginTouchRoom
import PaperAlignment.ShapeReadReady
import PaperAlignment.ShapeChordWaveChecks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segTouchRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Outer Charge

open Outer.Residual


open Residual.Touch RealAxis.HeatSymbol

def segmentScale (φ ψ : UnitTorusMollifier) := 8*(segmentD φ ψ)^2

theorem segment_read_controlled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj hy
    let T := amplitudeSq h.data.i a.S h.data.g
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    Controlled (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a h.data.g h.data.c T (segmentScale φ ψ) J := by
  let C := 2+32*segmentScale φ ψ
  let D := segmentD φ ψ
  let H₀ := historyFactor q (2+1) B
  have hc : 0 ≤ C := by unfold C segmentScale; positivity
  filter_upwards [eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),
    clip_rate C (clipFee B D),history_rate C H₀ q.setup.loss.K (half_pos hb) hc]
    with A hn hc' hh'
  intro tₛ htₛ s w h hA hg hq j hj y hy ha hm a T hu hx
  let V := Seed.copy W 0
  have hi := point_clear (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (hn.trans hA) h.data
  have hD := segment_probe φ ψ htₛ h.data.i hi
  obtain ⟨hl,ha'⟩ := point_scale h.data hu hJ hm
  have he : T = h.data.g^2*(a.S^2/h.data.i.ε^4) := by unfold T amplitudeSq; ring
  obtain ⟨ha'',hclip⟩ := hc' (sq_pos_of_pos h.data.g_positive) hq hl hx
  have hhist := hh' hg hl (Nat.cast_nonneg j) ((Nat.cast_le.mpr hj).trans s.grid.count)
    (show 0 ≤ readFee s a.S b by unfold readFee; positivity)
    (h.readFee_limit hA a.positive b)
  obtain ⟨htf,hnf⟩ := Residual.contract a h.cube rfl
  have hf : Free (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i a h.data.g T (segmentScale φ ψ) :=
    ⟨by unfold T amplitudeSq;positivity,he.trans_le ha'',by unfold segmentScale;positivity,⟨_,htf⟩,hnf,
      source_covered (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i a.S h.data.g hD⟩
  refine ⟨hf,hJ,ha',history (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i a hf (clip_covered (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i (s.start 0).hb hu hD)
    (S := fun l z => (a.S:ℂ) • h.layerDelta l z) (n := j) (C := readFee s a.S b) ?_
    (h.layer_split hj hy) ?_ ?_⟩
  · intro l hl'
    exact m.increase_covered W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l (hl'.trans_le hj) (Real.exp_pos _).le a.positive
      (ha l hl') (h.layer_bound l (hl'.trans_le hj))
  · change 2*(C*(clipFee B D*T^6)) ≤ _
    rw [he]
    exact hclip
  · rw [he]
    exact hhist

theorem segment_touch_joint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ η : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj hy
    let T := amplitudeSq h.data.i a.S h.data.g
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    Joint (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) η (Seed.copy W 0) h.data.i a h.data.g h.data.c T (segmentScale φ ψ) (rawScale η) J := by
  let C := 2+32*rawScale η
  let D := segmentD φ ψ
  let H₀ := historyFactor q (2+1) B
  have hc : 0 ≤ C := by unfold C rawScale; positivity
  filter_upwards [segment_read_controlled W φ ψ m B J hb hJ,eventually_ge_atTop (2*(η.radius+3)),eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),
    clip_rate C (clipFee B D),history_rate C H₀ q.setup.loss.K (half_pos hb) hc]
    with A hc₀ hnη hn hc' hh'
  intro tₛ htₛ s w h hA hg hq j hj y hy ha hm a T hu hx
  let V := Seed.copy W 0
  have hi := point_clear (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (hn.trans hA) h.data
  have hD := segment_probe φ ψ htₛ h.data.i hi
  obtain ⟨hl,-⟩ := point_scale h.data hu hJ hm
  have he : T = h.data.g^2*(a.S^2/h.data.i.ε^4) := by unfold T amplitudeSq; ring
  obtain ⟨ha'',hclip⟩ := hc' (sq_pos_of_pos h.data.g_positive) hq hl hx
  have hhist := hh' hg hl (Nat.cast_nonneg j) ((Nat.cast_le.mpr hj).trans s.grid.count)
    (show 0 ≤ readFee s a.S b by unfold readFee; positivity)
    (h.readFee_limit hA a.positive b)
  obtain ⟨htf,hnf⟩ := Residual.contract a h.cube rfl
  have hη := η.exists_initialNoiseTest_scale.choose_spec.2 _ h.data.i.positive
    (point_clear η (hnη.trans hA) h.data)
  have hf : Free η V h.data.i a h.data.g T (rawScale η) :=
    ⟨by unfold T amplitudeSq;positivity,he.trans_le ha'',by unfold rawScale;positivity,⟨_,htf⟩,hnf,
      source_covered η V h.data.i a.S h.data.g hη⟩
  refine ⟨hc₀ htₛ h hA hg hq hj hy ha hm hu hx, hf,
    mixed_history (φ:=(Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ)) hf (clip_covered (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i (s.start 0).hb hu hD)
    (S := fun l z => (a.S:ℂ) • h.layerDelta l z) (n := j) (C := readFee s a.S b) ?_
    (h.layer_split hj hy) ?_ ?_⟩
  · intro l hl'
    exact m.increase_covered W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l (hl'.trans_le hj) (Real.exp_pos _).le a.positive
      (ha l hl') (h.layer_bound l (hl'.trans_le hj))
  · change 2*(C*(clipFee B D*T^6)) ≤ _
    rw [he]
    exact hclip
  · rw [he]
    exact hhist

end Room
end Gauge
end Critical.Shield.Method.Vary
