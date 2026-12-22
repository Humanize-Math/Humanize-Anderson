import Critical.SpatialFourthScale

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthHeatProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))


open Method
open scoped ENNReal
namespace Fourth
local notation "V" => UnitTorusL2
local notation "α" => matrixHeat G hG

theorem green_size (a : HeatSymbol) (ht : 0 < t) (v : V) :
    ‖green a t v‖ ≤ t*‖v‖ := by
  let b (k) := (cutoffGreenSymbol t (a.ω k) : ℂ)
  have hb (k) : ‖b k‖ ≤ t := by
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg
      (cutoffGreenSymbol_pos ht (a.pos k)).le]
    exact cutoffGreenSymbol_le_time (a.pos k)
  have he : green a t = torusFourierMultiplier b ht.le hb := by
    ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [green_repr a ht,torusFourierMultiplier_repr]
  rw [he]
  exact ((torusFourierMultiplier b ht.le hb).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

theorem heat_size (a : HeatSymbol) (t : ℝ) (v : V) : ‖heat a t v‖ ≤ ‖v‖ :=
  ((heat a t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (norm_heat a t) (norm_nonneg _)).trans_eq (one_mul _))

theorem split (a : HeatSymbol) (ht : 0 < t) (v : V) :
    green a t v = heat a (t/4) (green a (3*(t/4)) v) + green a (t/4) v := by
  have hh : 0 < t/4 := by positivity
  have hu : 0 < 3*(t/4) := by positivity
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,lp.coeFn_add,Pi.add_apply,green_repr a ht,heat_repr a hh,green_repr a hu,
    green_repr a hh,← mul_assoc,← add_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  have he : freeHeatSymbol t (a.ω k) =
      freeHeatSymbol (t/4) (a.ω k)*freeHeatSymbol (3*(t/4)) (a.ω k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [cutoffGreenSymbol,he]
  congr 2
  ring

theorem fundamental (a : HeatSymbol) (ht : 0 < t) (f : UnitTorusDomain) :
    (f:V) = heat a t f + green a t (a.D f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,lp.coeFn_add,Pi.add_apply,heat_repr a ht,green_repr a ht,D_repr,
    ← mul_assoc,← add_mul,← Complex.ofReal_mul,← Complex.ofReal_add,cutoffGreenSymbol_mul_mass (a.pos k),
    add_sub_cancel,Complex.ofReal_one,one_mul]

end Fourth
end Critical.Shield.Spatial
