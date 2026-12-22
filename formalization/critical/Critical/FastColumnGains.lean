import Critical.FastColumnSteps

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnGainsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnGainsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

def band (μ : Measure Ω) (d : Modes.Sample Ω) (s t : ℝ) (a : Coordinates.Kinetic) (k : I) :=
  heatBands μ (ordinary d s a 0) d s t a k + heatBands μ (ordinary d t a 0) d s t a k

def bandMark (μ : Measure Ω) (d : Modes.Sample Ω) (s t : ℝ)
    (a L : Coordinates.Kinetic) (P : Ω → Op) (σ : ℝ) (k : I) :=
  2*heatBands μ (observed d s a L P σ) d s t a k +
  2*motionBands μ (ordinary d t a 0) d s t a L P σ k

namespace Secure
variable (h : Secure d s a H) (g : Secure d t a M)
include h g

theorem band_sum (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasSum (band μ d s t a)
      (gain μ (ordinary d s a 0) (heatFlow d s t a)) := by
  have hh := (h.heat_bands g (h.ordinary_mem (μ := μ) 0)).add
    (h.heat_bands g (g.ordinary_mem (μ := μ) 0))
  have he : ordinary d t a 0 = ordinary d s a 0 + heatFlow d s t a := funext (h.increment g)
  rw [he,cov_sum (h.ordinary_mem (μ := μ) 0) (h.flow_mem g) (h.flow_mem g)] at hh
  unfold gain
  rw [two_mul,add_assoc]
  rw [← he] at hh
  exact hh

theorem bandMark_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Coordinates.Kinetic)
    (hp : Mark P) (σ : ℝ) :
    HasSum (bandMark μ d s t a L P σ)
      (gainMark μ (ordinary d s a 0) (heatFlow d s t a) (observed d s a L P σ)
        (heatMark d s t a L P σ)) := by
  have hh := ((h.heat_bands g (h.observed_mem (μ := μ) L hp σ)).mul_left 2).add
    ((h.motion_bands g (g.ordinary_mem (μ := μ) 0) L hp σ).mul_left 2)
  have he : ordinary d t a 0 = ordinary d s a 0 + heatFlow d s t a := funext (h.increment g)
  rw [he,cov_sum (h.ordinary_mem (μ := μ) 0) (h.flow_mem g) (h.flow_mark_mem g L hp σ),
    cov_swap μ (observed d s a L P σ)] at hh
  unfold gainMark
  rw [add_comm (2*cov μ _ _) (2*cov μ _ _),add_assoc,← mul_add]
  rw [← he] at hh
  exact hh

end Secure

theorem pair_limits {α : Type*} {f g : α → ℝ} {a b e : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ J : Finset α, (∑ k ∈ J, (|f k|+|g k|)) ≤ e) : |a|+|b| ≤ e := by
  refine le_of_tendsto (hf.abs.add hg.abs) (Eventually.of_forall fun J => ?_)
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  exact h J

/-- Scalar reference profiles are separated from both sampled third cumulants. -/
theorem Secure.from_profiles (h : Secure d s a H) (g : Secure d t a M) (hp : Mark P)
    {τ E F c u : ℝ} {J : I → ℝ} (hc : HasSum w c) (hu : HasSum J u)
    (hr : |c - leading a*(primary μ d s a)^2*τ| +
          |u - (2*leading a * primary μ d s a * velocity μ d s a L P σ +
             leadingMark a L*(primary μ d s a)^2)*τ| ≤ F)
    (he : ∀ T : Finset I, (∑ k ∈ T, (|band μ d s t a k - w k| +
        |bandMark μ d s t a L P σ k - J k|)) ≤ E) :
    Contractions μ d s t a L P σ τ (E+F) := by
  have hh := pair_limits ((h.band_sum g μ).sub hc) ((h.bandMark_sum g μ L hp σ).sub hu) he
  unfold Contractions
  dsimp only
  refine (add_le_add (abs_sub_le _ c _) (abs_sub_le _ u _)).trans ?_
  linarith only [hh,hr]

end Critical.LinearFlow.Meter

