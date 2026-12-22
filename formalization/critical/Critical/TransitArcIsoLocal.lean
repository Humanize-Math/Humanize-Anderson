import Critical.TransitArcIsoRitz
import Critical.TransitMomentLocal

import Critical.AlarmAgreement

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcIsoLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => β/2
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


open Strip

theorem iso_stable {U : ℝ} (hu : 0 ≤ U) (hr : s.IsoRitz h hj hy U)
    (x : UnitTorus) (f : UnitTorusL2)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt t₀) 1) f‖ ≤ Real.exp 5)
    (z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj hy) x,
       (m.data W φ h.data.i s.grid j (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j (restore W z') a b).re) :
    ‖(c₀).fixedG z f - (c₀).fixedG z' f‖ ≤ 3*t₀*U := by
  have hδ : 0 < γ := half_pos q.beta
  exact OffBall.Source.Mark.stable (h.fixedStage hj hy z) (h.fixedStage hj hy z') hδ hu
    le_rfl le_rfl (by rw [zero_mul]; positivity) (hr z x f hp) (hr z' x f hp)
    (h.slot_form z z' hh)

theorem iso_local {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ t₀) (hr : s.IsoRitz h hj hy U)
    (z : ℕ → Ω) (x : UnitTorus) (f : UnitTorusL2) (hf : ‖f‖ ≤ 1)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt t₀) 1) f‖ ≤ Real.exp 5) :
    ‖⟪unitVector,(c₀).fixedG z f⟫_ℂ‖ ≤ slotConst (β/2)*A^4*t₀^2 := by
  have hδ : 0 < γ := half_pos q.beta
  have hS := (c₀).positive
  obtain ⟨u,h₁,h₂⟩ := h.fixed_ritz_close hj hy z (mul_nonneg hδ.le (sq_nonneg _)) (hr z x f hp)
  rw [mul_div_cancel_left₀ _ hδ.ne',Real.sqrt_sq hu] at h₂
  refine slot_estimate (by linarith only [s.large]) hS (h.shot_unit hj hy) ?_ h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hu' hS.le))
  exact (((c₀).fixedG z).le_of_opNorm_le ((c₀).fixed_spec h.near q.short z).2 f).trans
    (mul_le_of_le_one_right (div_nonneg hS.le (half_pos q.beta).le) hf)

end Room
end Gauge
end Critical.Shield.Method.Vary
