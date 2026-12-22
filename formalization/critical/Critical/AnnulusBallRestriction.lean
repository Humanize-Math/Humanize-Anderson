import Critical.AnnulusBallNearby

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallRestrictionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
open Tangent Even
variable {h : s.Room w} {l : ℕ} {a c κ : ℝ} {D : ℕ}
local notation "r" => Real.sqrt (s.grid.t (l+1))

theorem RawCells.touch_fee (hr : h.RawCells j κ (256*(c+2)))
    (hl : l < j) (hj : j ≤ s.grid.k) (hb : s.buffer ≤ κ*r)
    {F : (ℕ → Ω) → ℝ} (hf : Measurable F) (y : UnitTorus) (ha : 0 ≤ a)
    (hp : Pieces W (κ*r) 128 F (A^D*a) (Real.exp (c*A)*a) ((A^36)⁻¹*a))
    (hfee : 7^4 * (Even.fee 128 A (min 1 κ) (256*(c+2)) (A^D*a) (Real.exp (c*A)*a)
        + (A^36)⁻¹*a) ≤ (A^32)⁻¹*a) :
    Bound ν₀ 128 ((h.touch l y).indicator F) ((A^32)⁻¹*a) := by
  refine Bound.mono ?_ hfee
  refine h.touch_sum l (by decide) (hl.trans_le hj) y hf ?_ ?_
  · have := s.pos
    unfold Even.fee
    positivity
  intro i
  refine hp.restrict (by decide) hf (h.occupied_meas l i) ?_
  intro u S hs
  refine (hr.charge hl hb i u hs).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) s.pos.le)) measureReal_nonneg

end Room

end Gauge
end Critical.Shield.Method.Vary

