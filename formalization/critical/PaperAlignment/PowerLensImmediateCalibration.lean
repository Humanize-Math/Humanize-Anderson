import Critical.SpatialRestartOrbitTerminalCalibration
import PaperAlignment.PowerLensImmediateHeight

/-! All three calibration identities at the actual starting signals. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateCalibrationorbitTerminalCalibrationBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

open Channel Alarm.OffBall Alarm.Selection Tangent.Radii
set_option Elab.async false
theorem motion_calibration (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      (∀ᶠ u in 𝓝 (-A,x,0), s.Room u) → (-A,x,0) ∈ Plate β J A →
      x.2.1^2 * A ≤ 128 → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {y : ℝ} (p : s.Shot y), y < -β*A →
        p.denominator h = p.calibration h ∧ x.2.1/4 ≤ -p.calibration h ∧
        -p.calibration h ≤ x.2.1*((2/β)^2 + 1/4) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [Reset.availability W φ m hB d h₁ hT hh hδ hu hg,
    Shot.terminal_feedback W φ m hB d h₂ hT hh hδ hu hg,
    ht.eventually (terminal_safe hc' d hh hB hδ hu hT h₃ hsc),
    eventually_ge_atTop (0:ℝ)] with R he hf hs hr
  filter_upwards [he,hf,ht.eventually hs] with J he hf hs
  obtain ⟨R₀,hR,hv⟩ := he
  filter_upwards [hf R₀ hR hv,Room.calibration_budget W φ m B,hs,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (5120*R)] with A hf hb hs hφ hn
  intro s x h hw hp hq hu₀ y p hy
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hp.2.2
    rwa [neg_neg] at hu
  have hj : s.grid.firstFace y ≤ s.grid.firstFace (-β*A) := by
    have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    have ht₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq he
    exact s.grid.first_le (hy.le.trans (s.grid.first_spec ht₀ he.ge).2.2)
  have ht₁ := hb h heps _ p.bound (hs h hs' hu₀ _ hj)
  have hC := p.calibrated h (h.observation_time p.bound p.arc) le_rfl
    (p.terminal_scalar h hr hn hq hu₀ hy) (hf p h hp hy hu₀ hw heps) ht₁
  have h₀ : 1 ≤ A := by linarith only [s.large]
  exact ⟨p.denominator_eq h (((h.annular_weight h₀).trans hC.1).trans (neg_le_abs _)),hC⟩
end Gauge
end Critical.Shield.Method.Vary
end

