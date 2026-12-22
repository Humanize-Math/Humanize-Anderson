import Critical.AnnulusFrozenVelocity
import Critical.AnnulusFeedback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenGateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open VaryMatrix
open scoped ContinuousMap
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

/-- With one decision symbol, the only cost of resampling comes from
the bounded potential, rather than a change of the kinetic matrix. -/
private theorem frozen_relative {Z : Type} [MeasurableSpace Z] (d : Sample Z)
    {t δ η : ℝ} (a : RealAxis.HeatSymbol) (x y : Z)
    (ht : 0 < t) (hd : 0 < δ)
    (hl : Screen.Lower a (Screen.form (d.A y)) t δ)
    (hv : ‖d.V x-d.V y‖ ≤ η) :
    Above a (d.A x) a (d.A y) t (17*η*(t/δ)) := by
  intro u
  have hg := hl u
  rw [Screen.mass] at hg
  have hm : ‖(u:UnitTorusL2)‖^2 ≤
      t/δ * Screen.level a (Screen.form (d.A y)) t u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ t/δ))
    exact le_of_eq (by field_simp; ring)
  have he : Screen.level a (Screen.form (d.A x)) t u -
      Screen.level a (Screen.form (d.A y)) t u =
      Local.quad (d.V x-d.V y) (u:UnitTorusL2) := by
    simp only [Screen.level,Screen.form,Sample.apply,inner_add_left,Complex.add_re,
      Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    ring
  have hh := (norm_nonneg _).trans hv
  have hq := (abs_le.mp ((Local.quad_bound (d.V x-d.V y) (u:UnitTorusL2)).trans
    (mul_le_mul hv hm (sq_nonneg _) hh))).2
  have hp := mul_nonneg hh (sq_nonneg ‖(u:UnitTorusL2)‖)
  linarith only [he,hq,hp,mul_le_mul_of_nonneg_left hm hh]

variable (h : s.Room w) (hj : j < s.grid.k) (z z' : ℕ → Ω)
def Room.frozenPoint (h : s.Room w) (j : ℕ) (z : ℕ → Ω) : Sample Unit where
  ref := (h.frozenStage j).ref
  V _ := h.frozenV j z
  meas _ := measurable_const
  symm _ := (h.frozenStage j).symm (restore W z)

include hj in
theorem frozen_gate {η : ℝ} (hv : ‖h.frozenV j z - h.frozenV j z'‖ ≤ η) :
    Above (decisionMatrix) (h.frozenLayer j z) (decisionMatrix) (h.frozenLayer j z')
      τ (17*η*(τ/δ₀)) :=
  frozen_relative (h.frozenStage j) (decisionMatrix) (restore W z) (restore W z')
    (s.grid.pos _) (hd₀) (h.frozen_sensor hj (restore W z')) hv

include hj in
theorem frozen_gate_mask {η ρ : ℝ} (hv : ‖h.frozenV j z - h.frozenV j z'‖ ≤ η)
    (hy : ∀ x, |m.input W s.grid ⌊A⌋₊ j (restore W z) x -
      m.input W s.grid ⌊A⌋₊ j (restore W z') x| ≤ ρ) (x : UnitTorus) :
    |h.frozenMask j z x - h.frozenMask j z' x| ≤ gateRate m switch_exists.choose*τ*η + jitterRate*ρ := by
  let L := switch_exists.choose
  have hl : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have ht := s.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := frozen_gate h hj z z' hv
  have h₂ := frozen_gate h hj z' z (by rwa [norm_sub_rev] : ‖h.frozenV j z' -
    h.frozenV j z‖ ≤ η)
  have ht₁ : ∀ x, |h.frozenOutput j z x - h.frozenOutput j z' x| ≤
      (L/m.H+L/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) :=
    decision_change (d := h.frozenPoint j z) (e := h.frozenPoint j z') (z := ())
      ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀)) (h.frozen_sensor hj (restore W z)) (h.frozen_sensor hj (restore W z'))
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ)
  let ξ := m.input W s.grid ⌊A⌋₊ j
  let b := (h.frozenNode j).smooth m.d (Real.sqrt_pos.mpr ht)
  let u := restore W z
  let v := restore W z'
  have hu := (h.frozenNode j).delta m.d (Real.sqrt_pos.mpr ht) u v x (fun y _ => ht₁ y)
  have hw := (jitter_control.choose_spec.2 (ξ u x) (ξ v x)).trans
    (mul_le_mul_of_nonneg_left (hy x) jitter_control.choose_spec.1)
  have hx (a : ℕ → Ω) : h.frozenMask j a x =
      ψ (b (restore W a) x + j₀ (ξ (restore W a) x)) := by
    rw [h.frozenMask_eq]
    exact congrArg (fun t => ψ (t + j₀ (ξ (restore W a) x)))
      (m.d.spread_eq (Real.sqrt_pos.mpr ht) (h.frozenNode j) (restore W a) x)
  rw [hx,hx,ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hu hw)) (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq ?_
  unfold gateRate jitterRate
  dsimp only [L]
  ring

end Gauge
end Critical.Shield.Method.Vary
