import Critical.ClockTreeModes

/-! Exact massive multiplier for the Green connector of a three-point tree. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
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


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

def massiveLeg (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  cutoff (t+arg G t k)

theorem leg_eq {t : ℝ} (ht : 0 < t) (z : Record.Box) (k : Grid 4) :
    massiveLeg z.matrix t k = t⁻¹ * cutoffGreenSymbol t (matrixSymbol z.matrix k) := by
  let c := matrixSymbol z.matrix k
  have hc : 0 < c := (HeatVectors.a z).pos k
  have hu : t+arg z.matrix t k = t*c := by unfold c arg matrixSymbol; ring
  rw [massiveLeg,hu,cutoff,show (fun q => Real.exp (-q*(t*c))) =
      fun q => Real.exp (q * -(t*c)) by funext q; congr 1; ring,
    intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr (mul_pos ht hc).ne'),
    integral_exp,smul_eq_mul,one_mul,zero_mul,Real.exp_zero,cutoffGreenSymbol,freeHeatSymbol,neg_mul]
  change _ = t⁻¹ * ((1-Real.exp (-(t*c)))/c)
  field_simp
  ring

local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))

theorem connector (z : Record.Box) (x : ℝ) (k : Grid 4) :
    (∫ s, paired k s ∂HeatVectors.green (Real.exp_pos x) z) =
      (massiveLeg z.matrix (radiusTime x) k : ℂ) := by
  let f : C(UnitTorus,ℂ) := ⟨_,continuous_unitTorusOperatorModeFn k⟩
  have hh := (HeatVectors.green_measure (Real.exp_pos x) z).choose_spec.2 f f _ _
    (torusOperatorMode_coe (L := 1) k) (torusOperatorMode_coe (L := 1) k)
  refine hh.symm.trans ?_
  rw [HeatVectors.K,ContinuousLinearMap.smul_apply,RealAxis.HeatSymbol.shortGreen_mode,
    HeatVectors.time_eq (Real.exp_pos x),inner_smul_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K, (torusOperatorMode_orthonormal 1).norm_eq_one,
    leg_eq (Mass.pos x),Complex.ofReal_mul]
  simp [radiusTime]
  rfl

def terms (f : Grid 4 → ℝ) (k : Legs) :=
  f (momentum k 0 1)+f (momentum k 0 2)+f (momentum k 1 0)+
  f (momentum k 1 2)+f (momentum k 2 0)+f (momentum k 2 1)

theorem output_test (z : Record.Box) (x : ℝ) (k : Legs) (h : conserved k) :
    (∫ u, test x k u * output (HeatVectors.a z) x x u) =
      ((radiusTime x*terms (massiveLeg z.matrix (radiusTime x)) k:ℝ):ℂ) := by
  letI : BorelSpace Vertices := ends_borel
  letI := HeatVectors.finite_green (Real.exp_pos x) z
  have hi : Integrable (uncurry (fun u s => test x k u * sumPattern x u s))
      ((volume : Measure Vertices).prod (HeatVectors.green (Real.exp_pos x) z)) :=
    (((test_cont x k).comp continuous_fst).mul (sum_cont x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [green_output,mul_left_comm _ ((Real.exp x ^ 2 : ℝ):ℂ)]
  rw [integral_const_mul,Complex.ofReal_mul]
  apply congrArg (((Real.exp x ^ 2 : ℝ):ℂ) * ·)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp_rw [six_modes x k h]
  let F (q i _ : Fin 3) := paired (momentum k q i)
  have hc (q i j : Fin 3) : Integrable (F q i j) (HeatVectors.green (Real.exp_pos x) z) :=
    ((Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn _).comp continuous_fst)).mul
      ((continuous_unitTorusOperatorModeFn _).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [six_integral F hc]
  simp only [F,six,terms,connector,Complex.ofReal_add]

end Triple
end Critical.TwoLoop.Physical.Character

