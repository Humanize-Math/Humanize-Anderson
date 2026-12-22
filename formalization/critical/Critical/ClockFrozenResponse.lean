import Critical.ClockFrozenJet

/-! Identification of the spectral contraction with the Green resolvent derivative. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic
local notation "e" => torusOperatorMode 1

def field (d : Modes.Sample Z) (x : ℝ) (b : Trajectory.Body) (z : Z) :=
  -d.V z + d.V z * reaction d (radiusTime x) (πₖ b) z * d.V z

variable (h : Secure d (radiusTime x) (πₖ b) M) (g : LinearFlow.Meter.Frame d (πₖ b))
include h g

theorem solve (k : Grid 4) (z : Z) :
    (refSum (radiusTime x) (πₖ b) k:ℂ) • reaction d (radiusTime x) (πₖ b) z (e k)
      + reaction d (radiusTime x) (πₖ b) z (d.V z (e k)) = e k := by
  have hh := h.solve_wave g k z
  rw [source,← LinearFlow.Meter.symbol_sub,sub_self,Complex.ofReal_zero,zero_smul,add_zero] at hh
  exact hh

theorem read (k : Grid 4) (z : Z) :
    ordinary d (radiusTime x) (πₖ b) k z = obs k (field d x b z) := by
  rw [ordinary,solve_entry ((torusOperatorMode_orthonormal 1).norm_eq_one k)
    (h.symmetric z) (solve h g k z)]
  change (⟪d.V z (e k),reaction d (radiusTime x) (πₖ b) z (d.V z (e k))⟫_ℂ).re -
    (⟪e k,d.V z (e k)⟫_ℂ).re = (⟪e k,field d x b z (e k)⟫_ℂ).re
  simp only [field,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_neg_right,Complex.add_re,Complex.neg_re,d.symm]
  ring

theorem vector_coeff (m k : Grid 4) (z : Z) :
    ⟪e k,vector d (radiusTime x) (πₖ b) m z⟫_ℂ =
      (((refSum (radiusTime x) (πₖ b) k)⁻¹:ℝ):ℂ) •
        torusOperatorKernelCoeff (field d x b z) k m := by
  let R := reaction d (radiusTime x) (πₖ b) z
  have he : vector d (radiusTime x) (πₖ b) m z = -R (d.V z (e m)) := by
    rw [LinearFlow.Meter.vector,LinearFlow.Meter.displacement,sub_eq_iff_eq_add,neg_add_eq_sub,eq_sub_iff_add_eq]
    exact solve h g m z
  have hh := congrArg (fun u => ⟪u,d.V z (e m)⟫_ℂ) (solve h g k z)
  simp only [inner_add_left,inner_smul_left,Complex.conj_ofReal,h.symmetric z _ _] at hh
  have hp := refSum_pos h.positive h.small k
  rw [he,inner_neg_right,smul_eq_mul,Complex.ofReal_inv,← div_eq_inv_mul,eq_div_iff
    (Complex.ofReal_ne_zero.mpr hp.ne')]
  simp only [torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,field,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    inner_add_right,inner_neg_right,← d.symm]
  rw [d.symm z (e k) (e m)]
  unfold R
  linear_combination -hh

theorem spectral_jet (hb : ‖πₖ b‖ < 1/8) (v : Trajectory.Body) (m : Grid 4) (z : Z) :
    let X := vector d (radiusTime x) (πₖ b) m z
    sumPart (G b) (G (b+v)-G b) x (field d x b z) m =
      -quadratic (screenJet (radiusTime x) (πₖ b) (πₖ v)) X X := by
  intro X
  have hh := (quadratic_series (slopeAt_sum h.positive h.small (πₖ v)) X).neg
  refine HasSum.tsum_eq (hh.congr_fun ?_)
  intro k
  rw [ref_direction hb]
  dsimp only [X]
  rw [vector_coeff h g,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,← abs_pow,
    abs_of_nonneg (sq_nonneg ((refSum (radiusTime x) (πₖ b) k)⁻¹))]
  ring

theorem identify_jet (hb : ‖πₖ b‖ < 1/8) (v : Trajectory.Body) (m : Grid 4) (z : Z) :
    let X := vector d (radiusTime x) (πₖ b) m z
    move (G b) (G (b+v)-G b) x (field d x b z) m =
      metricSymbol (πₖ v) m +
        (2 * metricSymbol (πₖ v) m * (refSum (radiusTime x) (πₖ b) m)⁻¹ *
          ordinary d (radiusTime x) (πₖ b) m z -
          quadratic (screenJet (radiusTime x) (πₖ b) (πₖ v)) X X) := by
  intro X
  rw [read h g]
  change axisValue _ _ + linear _ _ _ _ * obs m (field d x b z) +
    sumPart _ _ _ _ _ = _
  rw [linear,tangent_change,spectral_jet h g hb,green_scalar h.positive h.small,
    show refSymbol (πₖ b) m = matrixSymbol (G b) m from rfl]
  dsimp only [X]
  ring

end Critical.TwoLoop.Physical.Frozen
