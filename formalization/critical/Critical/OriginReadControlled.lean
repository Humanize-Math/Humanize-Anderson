import Critical.OriginJetChecks
import Critical.ResidualPhysical

/-! The two-sided trial estimates hold over the whole sliding
grid. Only the length used for counting layers is rounded. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originRdControlInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def readFee (s : Gauge W φ m B A) (t b : ℝ) :=
  (t*(2*(q.setup.potential/s.startTime)))^2*9*Real.sqrt (Real.sqrt (Real.exp (-b*A)))

theorem readFee_limit (hu : A ≤ -w.1) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    readFee s t b ≤ t^2/h.data.i.ε^4*historyFactor q (2+1) B * Real.exp (-(b/2/2)*A) := by
  refine le_trans ?_ (h.fee_limit hu ht (b/2))
  have he : Real.sqrt (Real.exp (-b*A)) = Real.exp (-(b/2)*A) := by
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    congr 1
    ring
  unfold readFee layerFee
  rw [he]
  gcongr;norm_num

theorem read_controlled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ}
    (hb : 0 < b) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj hy
    let T := amplitudeSq h.data.i a.S h.data.g
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    Controlled φ (Seed.copy W 0) h.data.i a h.data.g h.data.c T (rawScale φ) J := by
  let C := 2+32*rawScale φ
  let D := φ.exists_initialNoiseTest_scale.choose
  let H₀ := historyFactor q (2+1) B
  have hc : 0 ≤ C := by unfold C rawScale; positivity
  filter_upwards [eventually_ge_atTop (2*(φ.radius+3)),
    clip_rate C (clipFee B D),history_rate C H₀ q.setup.loss.K (half_pos hb) hc]
    with A hn hc' hh'
  intro s w h hA hg hq j hj y hy ha hm a T hu hx
  let V := Seed.copy W 0
  have hi := point_clear φ (hn.trans hA) h.data
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ h.data.i.positive hi
  obtain ⟨hl,ha'⟩ := point_scale h.data hu hJ hm
  have he : T = h.data.g^2*(a.S^2/h.data.i.ε^4) := by unfold T amplitudeSq; ring
  obtain ⟨ha'',hclip⟩ := hc' (sq_pos_of_pos h.data.g_positive) hq hl hx
  have hhist := hh' hg hl (Nat.cast_nonneg j) ((Nat.cast_le.mpr hj).trans s.grid.count)
    (show 0 ≤ readFee s a.S b by unfold readFee; positivity)
    (h.readFee_limit hA a.positive b)
  obtain ⟨htf,hnf⟩ := Residual.contract a h.cube rfl
  have hf : Free φ V h.data.i a h.data.g T (rawScale φ) :=
    ⟨by unfold T amplitudeSq;positivity,he.trans_le ha'',by unfold rawScale;positivity,⟨_,htf⟩,hnf,
      source_covered φ V h.data.i a.S h.data.g hD⟩
  refine ⟨hf,hJ,ha',history φ V h.data.i a hf (clip_covered φ V h.data.i (s.start 0).hb hu hD)
    (S := fun l z => (a.S:ℂ) • h.layerDelta l z) (n := j) (C := readFee s a.S b) ?_
    (h.layer_split hj hy) ?_ ?_⟩
  · intro l hl'
    exact m.increase_covered W φ h.data.i s.grid B h.data.c h.data.kinetic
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
