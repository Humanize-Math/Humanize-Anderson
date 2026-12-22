import Critical.ClockWickMeasured
import Critical.MeanClosed
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.PhysicalMarkedMeanShape

/-! Subtract the diagonal heat mass before testing the mean multiplier. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean


omit [MeasurableSpace Z] in
theorem identity_test (x : ℝ) (k : Grid 4) :
    (∫ z : Fin 1 → UnitTorus, read x (k,k) (0,z 0) *
      (compactDiagonalProfile4 1 (radiusTime x/16) z : ℂ)) = 1 := by
  let F (p : Pair) := read x (k,k) p * physicalHeatSmoothedKernel (peeling x) 1 p
  have hc : Continuous F := (read_cont _ _).mul (continuous_physicalHeatSmoothedKernel (peeling x) _)
  have he (t : UnitTorus) (p : Pair) : F (t + p.1,t + p.2) = F p := by
    unfold F
    rw [read_shift]
    rcases p with ⟨p,q⟩
    rw [physicalHeatSmoothedKernel_one_eq,physicalHeatSmoothedKernel_one_eq,
      add_sub_add_left_eq_sub]
  have hi := pair_origin hc he
  unfold F at hi
  rw [represented,torusOperatorKernelCoeff] at hi
  change ⟪torusOperatorMode 1 k,torusOperatorMode 1 k⟫_ℂ = _ at hi
  rw [
    inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one,
    RCLike.ofReal_one,one_pow] at hi
  refine Eq.trans ?_ hi.symm
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [compactDiagonalProfile4_oneSlot_eq (peeling x),physicalHeatSmoothedKernel_one_eq,
      zero_sub,compactTorusHeat4_even])

theorem tested_remove (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x)
    (k : Grid 4) :
    average μ V (k,k) - (∫ z, Mean.first μ V x z) =
      ∫ z : Fin 1 → UnitTorus, read x (k,k) (0,z 0) *
        removeCumulantDiagonal (radiusTime x/16) (Mean.first μ V x) z := by
  let T (z : Fin 1 → UnitTorus) := read x (k,k) (0,z 0)
  let m := ∫ z, Mean.first μ V x z
  let f := Mean.first μ V x
  let g (z : Fin 1 → UnitTorus) : ℂ := compactDiagonalProfile4 1 (radiusTime x/16) z
  have ht : Continuous T := (read_cont _ _).comp (continuous_const.prodMk (continuous_apply 0))
  have hg : Continuous g := by
    have hu : g = fun z : Fin 1 → UnitTorus => physicalHeatSmoothedKernel (peeling x) 1 (z 0,0) :=
      funext fun z => by
        unfold g
        rw [compactDiagonalProfile4_oneSlot_eq (peeling x),
        physicalHeatSmoothedKernel_one_eq,sub_zero]
    rw [hu]
    exact (continuous_physicalHeatSmoothedKernel (peeling x) 1).comp
      ((continuous_apply 0).prodMk continuous_const)
  have hi := (ht.mul (first_cont μ x hl)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hi' := (ht.mul hg).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [measured hl hs k,show (∫ z, Mean.first μ V x z) = m*(∫ z, T z * g z)
    by rw [show (∫ z, T z * g z) = 1 from identity_test x k,mul_one],
    ← integral_const_mul,← integral_sub hi (hi'.const_mul m)]
  exact integral_congr_ae (.of_forall fun z => by
    change T z*f z-m*(T z*g z)=T z*(f z-m*g z)
    ring)

end Critical.TwoLoop.Physical.Character
