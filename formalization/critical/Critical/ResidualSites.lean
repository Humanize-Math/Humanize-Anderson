import Critical.ResidualTotal
import Critical.AlarmMassSlices

/-! Localized readings assembled from the restrictions of the
constant Fourier mode to a partition of the torus. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsSitesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsSitesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}


def coefficient (V J δ : ℝ) := 1+256*valuePrice V J δ

theorem coefficient_one {V J δ : ℝ} (hv : 0 ≤ V) (hj : 0 ≤ J) (hd : 0 < δ) :
    1 ≤ coefficient V J δ := by
  apply le_add_of_nonneg_right
  unfold valuePrice gapPrice
  positivity

def sites (γ c : ℝ) (b : Seed.Cover w) (j l : Fin b.n) : Ω → ℂ :=
  value φ W i y γ c (slice b j unitVector) (slice b l unitVector)

theorem site_sum (γ c : ℝ) (b : Seed.Cover w) (z : Ω) :
    probeValue (remainder φ W i y γ c) 0 z = ∑ j, ∑ l, sites φ W i y γ c b j l z := by
  let T := remainder φ W i y γ c z
  change ⟪unitVector,T unitVector⟫_ℂ =
    ∑ j, ∑ l, ⟪slice b j unitVector,T (slice b l unitVector)⟫_ℂ
  simp_rw [← inner_sum,← map_sum,slice_sum,← sum_inner,slice_sum]

variable {φ W i y} {V J : ℝ}

theorem Controlled.site (h : Controlled φ W i y γ c A V J) (hw : 0 < w)
    (ht : y.S=w^2) (b : Seed.Cover w) (j l : Fin b.n) :
    RMS P (sites φ W i y γ c b j l) (w^2*(coefficient V J δ*A^2)) := by
  have hv := h.cost
  have hj := h.nn
  have hd := y.pos
  have hp : 0 ≤ valuePrice V J δ := by unfold valuePrice gapPrice;positivity
  refine (h.value_second _ _).weaken ?_
  rw [ht,div_le_iff₀ (sq_pos_of_pos hw)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (slice_unit b j hw)
    (mul_nonneg hp (sq_nonneg _))) (slice_unit b l hw) (norm_nonneg _) (by positivity)).trans ?_
  unfold coefficient
  linarith only [show 0 ≤ w^4*A^2 by positivity]

end Residual

end Critical.Trajectory.FirstContact.Outer
