import PaperAlignment.WaveAverageRaw
import PaperAlignment.CommonRadius
import Critical.SpatialKernelAdjust

/-! Identification with the matrix-smoothed physical entry used
in the locality estimates, including the radius normalization. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
open Waves Waves.Kernel
namespace Comparison

open MatrixSmoothing
variable {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (w : Waves.Kernel.Width y)
  (ht : w.t = σ*y.S) (ha : y.a.ω = matrixSymbol w.G)

private theorem mode_vector {t : ℝ} (ht : 0 < t) (x : UnitTorus) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (physicalHeatVector ht x) k =
      (Real.exp (-t*frequency k) : ℂ) * conj (torusOperatorModeFn 1 k x) := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,← inner_conj_symm,
    OffBall.Gaussian.heat_coeff,map_mul,Complex.conj_ofReal]

private theorem split_symmetric (u v : UnitTorusL2) :
    ⟪w.split u,v⟫_ℂ = ⟪u,w.split v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (w.split u) v,← e.inner_map_map u (w.split v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (w.split u) k,e v k⟫_ℂ = ⟪e u k,e (w.split v) k⟫_ℂ
  simp only [e,Waves.Kernel.Width.split,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

include ht ha
theorem split_leg (x : UnitTorus) :
    w.split (physicalHeatVector (L:=1) w.strip_pos x) = leg y.a hσ hu y.positive x := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Waves.Kernel.Width.split,torusFourierMultiplier_repr,leg,map_smul,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,reserve,torusFourierMultiplier_repr,mode_vector,mode_vector,
    ← mul_assoc,← mul_assoc,← mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 2
  rw [Waves.Kernel.Width.quotient,MatrixSmoothing.multiplier,div_mul_eq_mul_div,←mul_div_assoc,
    div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  rw [ha,matrixSymbol,Waves.Kernel.Width.shape,ht]
  congr 2
  ring

theorem physical_raw (ω : Space Ω) (z : UnitTorus × UnitTorus) :
    paperHeatEntry y hσ hu ω z = ((y.S^3:ℝ):ℂ)*w.raw ω z := by
  rw [paperHeatEntry,legEntry_eq,Waves.Kernel.Width.raw,physicalHeatSmoothedKernel,
    Waves.Kernel.Width.core,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← split_symmetric,split_leg hσ hu w ht ha,split_leg hσ hu w ht ha]
  rw [show -y.unsmoothed.V ω = y.G ω - y.a.shortGreen y.s by
    change -(-(y.G ω - y.a.shortGreen y.s)) = _;rw [neg_neg]]

end Comparison
end Critical.Shield.Reset
end
