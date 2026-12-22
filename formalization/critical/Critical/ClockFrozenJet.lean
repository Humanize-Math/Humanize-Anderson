import Critical.ClockFrozenRate
import Critical.FastWaveRead

/-! The heat connector is minus the derivative of the screening, conjugated by the free Green kernel. -/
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

theorem tangent_change (b v : Trajectory.Body) (k : Grid 4) :
    axisValue (G (b+v)-G b) k = metricSymbol (πₖ v) k := by
  have he : G (b+v)-G b = Matrix.of (fun i j => πₖ v (index i j)) := by
    ext i j
    rw [Matrix.sub_apply,G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub]
    change ((b.2.2 (index i j) + v.2.2 (index i j)) - b.2.2 (index i j)) = _
    rw [add_sub_cancel_left]
    rfl
  rw [he]
  rfl

theorem ref_deriv (ht : 0 < t) (u L : Coordinates.Kinetic) (s : ℝ) (k : Grid 4)
    (hu : ‖u+s • L‖ ≤ 1/8) :
    HasDerivAt (fun a : ℝ => refSum t (u+a • L) k)
      (metricSymbol L k + slopeAt t (u+s • L) L k) s := by
  have hd : HasDerivAt (fun a : ℝ => refSymbol (u+a • L) k) (metricSymbol L k) s := by
    simp_rw [LinearFlow.Meter.symbol_add]
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol L k)).const_add
      (refSymbol u k))
  exact hd.add (corrSlope_deriv ht (refSymbol_pos hu k) hd)

theorem ref_direction (hb : ‖πₖ b‖ < 1/8) (v : Trajectory.Body) (x : ℝ)
    (k : Grid 4) :
    connector (G b) (G (b+v)-G b) x k =
      -slopeAt (radiusTime x) (πₖ b) (πₖ v) k *
        (refSum (radiusTime x) (πₖ b) k)⁻¹^2 := by
  have ht := Mass.pos x
  have hd := ref_deriv ht (πₖ b) (πₖ v) 0 k (by simpa only [zero_smul,add_zero] using hb.le)
  have he := hd.inv (by simpa only [zero_smul,add_zero] using (refSum_pos ht hb.le k).ne')
  have hp := Return.Kinetic.response_deriv (radiusTime x) 0 (G b) (G (b+v)-G b) k
    (by simpa only [zero_smul,add_zero] using Return.Kinetic.symbol_pos (cube b hb.le) k)
  have h₀ : (fun a : ℝ => (refSum (radiusTime x) (πₖ b+a • πₖ v) k)⁻¹) =ᶠ[𝓝 0]
      (fun a : ℝ => cutoffGreenSymbol (radiusTime x)
        (matrixSymbol (G b+a • (G (b+v)-G b)) k)) := by
    have hc : Continuous (fun a : ℝ => ‖πₖ b+a • πₖ v‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hb :
      ‖πₖ b+(0:ℝ) • πₖ v‖ < 1/8))] with a ha
    rw [green_scalar ht ha.le,LinearFlow.Meter.symbol_add,Return.Kinetic.symbol_add,
      show Return.Kinetic.tangent (G (b+v)-G b) k = metricSymbol (πₖ v) k from
        tangent_change b v k]
    rfl
  have hj := (he.congr_of_eventuallyEq h₀.symm).unique hp
  simp only [zero_smul,add_zero] at hj
  rw [connector,tangent_change,← hj,show cutoffGreenSymbol (radiusTime x) (matrixSymbol (G b) k) =
    (refSum (radiusTime x) (πₖ b) k)⁻¹ from (green_scalar ht hb.le k).symm]
  ring

theorem quadratic_series {f : Grid 4 → ℝ} (hf : Summable f) (u : UnitTorusL2) :
    HasSum (fun k => f k * ‖⟪e k,u⟫_ℂ‖^2) (quadratic (harmonics f) u u) := by
  have hs := ((((harmonics_sum hf).hasSum.mapL (ContinuousLinearMap.apply ℂ UnitTorusL2 u)).mapL
    (innerSL ℂ u)).mapL Complex.reCLM)
  refine hs.congr_fun fun k => ?_
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,innerSL_apply,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,tone,ContinuousLinearMap.smulRight_apply,
    inner_smul_right,Complex.reCLM_apply,Complex.re_ofReal_mul]
  rw [show ⟪u,e k⟫_ℂ = conj ⟪e k,u⟫_ℂ from (inner_conj_symm _ _).symm,
    Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_re]

end Critical.TwoLoop.Physical.Frozen
