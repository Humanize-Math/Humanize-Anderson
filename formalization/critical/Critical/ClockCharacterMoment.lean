import Critical.ClockCharacterCenter

/-! The projected second and third moments as heat-cumulant coefficients. -/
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



def covariance (μ : Measure Z) (V : Z → UnitTorusOperator) (m k : Grid 4) :=
  ∫ z, ‖Mass.coeff (V z (torusOperatorMode 1 m) -
    (Projection.mode μ V m : ℂ) • torusOperatorMode 1 m) k‖^2 ∂μ

def twin (m k : Grid 4) : Fin 2 → Frequencies := ![(k,m),(m,k)]
def triple (k : Grid 4) : Fin 3 → Frequencies := ![(k,0),(0,k),(0,0)]

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h

omit [IsProbabilityMeasure μ] in
theorem diagonal (m : Grid 4) : average μ V (m,m) = (Projection.mode μ V m:ℂ) := by
  rw [Projection.mode,← integral_complex_ofReal,average]
  refine integral_congr_ae (.of_forall fun z => ?_)
  let u := torusOperatorMode 1 m
  have he : conj ⟪u,V z u⟫_ℂ = ⟪u,V z u⟫_ℂ := (inner_conj_symm _ _).trans (h.symm z _ _)
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    change (⟪u,V z u⟫_ℂ).im = 0
    linarith only [hi]

include hs

theorem actual (m k : Grid 4) (z : Z) :
    centered μ V (k,m) z = Mass.coeff (V z (torusOperatorMode 1 m) -
      (Projection.mode μ V m:ℂ) • torusOperatorMode 1 m) k := by
  simp only [centered,sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,
    Mass.coeff,inner_sub_right,inner_smul_right]
  by_cases hk : k = m
  · subst k
    simp only [diagonal h,inner_self_eq_norm_sq_to_K,
      (torusOperatorMode_orthonormal 1).norm_eq_one m,RCLike.ofReal_one,one_pow,mul_one]
  rw [off h hs m k hk,(torusOperatorMode_orthonormal 1).2 hk,mul_zero]

theorem pair_mass (m k : Grid 4) :
    (∫ z, test x (twin m k) z * tensor μ V x z) = (covariance μ V m k : ℂ) := by
  rw [← center h μ (twin m k) (by decide) (fun i => average μ V (twin m k i)),
    uvOrderedCumulant_two]
  change ((∫ z, centered μ V (k,m) z * centered μ V (m,k) z ∂μ) -
    (∫ z, centered μ V (k,m) z ∂μ) * ∫ z, centered μ V (m,k) z ∂μ) = _
  rw [centered_zero h,zero_mul,sub_zero,covariance,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [show (m,k) = Prod.swap (k,m) from rfl,reverse h,Complex.mul_conj,← Complex.sq_norm,actual h hs]

theorem triple_mass (k : Grid 4) :
    (∫ z, test x (triple k) z * tensor μ V x z) = (Mass.component μ V k:ℂ) := by
  rw [← center h μ (triple k) (by decide) (fun i => average μ V (triple k i))]
  have he : (fun i z => sample V (triple k i) z - average μ V (triple k i)) =
      ![centered μ V (k,0),centered μ V (0,k),centered μ V (0,0)] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨_,hk⟩ := bounded h μ (k,0)
  obtain ⟨_,hl⟩ := bounded h μ (0,k)
  obtain ⟨_,hu⟩ := bounded h μ (0,0)
  have ht := Force.split_two μ hk hl hu
  rw [centered_zero h,centered_zero h,zero_mul,mul_zero,add_zero,add_zero] at ht
  rw [he,← ht,Force.covariance,centered_zero h,mul_zero,sub_zero]
  dsimp only [Mass.component,Pi.mul_apply]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hz : centered μ V (0,0) z = (centeredMode μ V z:ℂ) :=
    (actual h hs 0 0 z).trans (h.field.center_mode μ z)
  dsimp only
  rw [hz,show centered μ V (0,k) z = conj (centered μ V (k,0) z) from reverse h μ (k,0) z,Complex.mul_conj,← Complex.sq_norm,actual h hs]
  rw [mul_comm,Complex.ofReal_mul]
  rfl

end Critical.TwoLoop.Physical.Character
