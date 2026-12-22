import Critical.TransitArcReplayLocalized

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplaySliceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r J C B : ℝ}
local instance arcReplaySliceSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

theorem replay_unit : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _

theorem replay_unit_le (hs : ‖S‖ ≤ A) : ‖S unitVector‖ ≤ A :=
  (S.le_of_opNorm_le hs _).trans_eq (by rw [replay_unit,mul_one])

theorem replay_inside (hw : 0 < w) (p : Cover w) (i : Fin p.n) (f : E₀) :
    Inside (slice p i f) (p.center i) (2*w) := by
  filter_upwards [slice_inside p i f] with z hz
  exact fun h => hz (fun h' => h (Metric.closedBall_subset_closedBall
    (by linarith only [hw] : w ≤ 2*w) h'))

namespace ReplayLocal
variable (h : ReplayLocal S T (p.center i) w A F)
include h

theorem pairing (f : E₀) (hf : Inside f (p.center i) (2*w)) :
    ‖⟪f,S unitVector-T unitVector⟫_ℂ‖ ≤ A*F*‖f‖ := by
  rw [inner_sub_right,← h.first,← h.last,← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [replay_unit,mul_one]
  exact h.near f hf

theorem slice_change (hw : 0 < w) (hF : 0 ≤ F) :
    ‖slice p i (S unitVector) - slice p i (T unitVector)‖ ≤ A*F := by
  have ha := (norm_nonneg _).trans h.left
  rw [← slice_sub]
  let g := S unitVector-T unitVector
  rcases eq_or_lt_of_le (norm_nonneg (slice p i g)) with he|he
  · exact he.symm.le.trans (by positivity)
  refine le_of_mul_le_mul_right ?_ he
  rw [← sq,norm_sq_eq_re_inner (𝕜 := ℂ),slice_inner]
  exact (Complex.re_le_norm _).trans (h.pairing _ (replay_inside hw p i g))

theorem cell_bounds (hw : 0 < w) (hF : 0 ≤ F) :
    |(⟪slice p i unitVector,S unitVector⟫_ℂ).re| ≤ A ∧
    |(⟪slice p i unitVector,S unitVector⟫_ℂ).re -
      (⟪slice p i unitVector,T unitVector⟫_ℂ).re| ≤ A*F := by
  have ha := (norm_nonneg _).trans h.left
  have he := (slice_norm p i unitVector).trans_eq replay_unit
  constructor
  · exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul he (replay_unit_le h.left) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)))
  rw [← Complex.sub_re,← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans ((h.pairing _ (replay_inside hw p i unitVector)).trans
    (mul_le_of_le_one_right (by positivity) he))

end ReplayLocal
end Critical.LinearFlow.Meter
