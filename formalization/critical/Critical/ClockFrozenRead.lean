import Critical.ClockFrozenSeries

/-! The two frozen readings split into centered insertions and their diagonal boundary terms. -/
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

open Character Quadrature Return.Difference
variable {G J : KineticMatrix} {η : ℝ}

variable {d : ℝ}

def boundary (μ : Measure Z) (V : Z → UnitTorusOperator) (G J : KineticMatrix) (x : ℝ)
    (m : Grid 4) :=
  linear G J x m * Projection.mode μ V m + connector G J x m * Projection.mode μ V m ^ 2

theorem square_split (hi : Inputs V D a x) (hs : Stationary μ V x) (m k : Grid 4) :
    (∫ z, ‖Character.sample V (k,m) z‖^2 ∂μ) =
      Character.covariance μ V m k + if k = m then Projection.mode μ V m ^ 2 else 0 := by
  have he := pair_moment hi hs m k
  rw [c₂,uvOrderedCumulant_two] at he
  change (∫ z, Character.sample V (k,m) z * Character.sample V (m,k) z ∂μ) -
    average μ V (k,m)*average μ V (m,k) = (Character.covariance μ V m k:ℂ) at he
  have hk (z) : Character.sample V (m,k) z = conj (Character.sample V (k,m) z) := by
    simp only [Character.sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,
      inner_conj_symm,hi.symm]
  simp only [hk,Complex.mul_conj,← Complex.sq_norm,integral_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [eq_add_of_sub_eq he,Complex.ofReal_add]
  by_cases hm : k = m
  · subst k
    rw [if_pos rfl,diagonal hi,Complex.ofReal_pow,sq]
  · rw [if_neg hm,off hi hs m k hm,zero_mul,Complex.ofReal_zero]

theorem mean_series (hi : Inputs V D a x) (hs : Stationary μ V x)
    (r : Rule G (radiusTime x) d) (hJ : ∀ i j, |J i j| ≤ η) (m : Grid 4) :
    HasSum (fun k => connector G J x k * Character.covariance μ V m k)
      (meanDot μ V G J x m - axisValue J m - boundary μ V G J x m) := by
  have hh := average_series hi r hJ μ m (F:=fun _ => 1) measurable_const
    (fun _ => (le_refl |(1 : ℝ)|))
  simp only [one_mul,square_split hi hs] at hh
  have hp : Integrable (fun z => obs m (V z)) μ :=
    (sample_bound hi (m,m)).choose_spec.integrable.re
  have he : meanDot μ V G J x m - axisValue J m - boundary μ V G J x m =
      (∫ z, sumPart G J x (V z) m ∂μ) - connector G J x m * Projection.mode μ V m ^ 2 := by
    unfold meanDot
    change (∫ z, axisValue J m + linear G J x m * obs m (V z) + sumPart G J x (V z) m ∂μ) -
      axisValue J m - boundary μ V G J x m = _
    have hi' : Integrable (fun z => axisValue J m + linear G J x m * obs m (V z)) μ :=
      (integrable_const _).add (hp.const_mul _)
    rw [integral_add hi' (integrable_series hi r hJ μ m),
      integral_add (integrable_const _) (hp.const_mul _),integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul,boundary,Projection.mode]
    ring
  rw [he]
  refine (hh.sub (hasSum_ite_eq m (connector G J x m * Projection.mode μ V m ^ 2))).congr_fun
    fun k => ?_
  by_cases hk : k = m
  · subst k
    simp [mul_add]
  · simp [hk,Ne.symm hk]

theorem var_series (hi : Inputs V D a x) (r : Rule G (radiusTime x) d)
    (hJ : ∀ i j, |J i j| ≤ η) (μ : Measure Z) [IsProbabilityMeasure μ] :
    HasSum (fun k => connector G J x k * Mass.component μ V k)
      (varianceDot μ V G J x / 2) := by
  let F (z : Z) := Kernel.constant V z - ∫ w, Kernel.constant V w ∂μ
  obtain ⟨A,hA⟩ := sample_bound hi (0,0)
  have hm : Measurable F := (show Measurable (Kernel.constant V) from
    Complex.measurable_re.comp hA.meas).sub measurable_const
  have hb (z) : |F z| ≤ A + |∫ w, Kernel.constant V w ∂μ| :=
    (abs_sub _ _).trans (add_le_add
      ((Complex.abs_re_le_norm (Character.sample V (0,0) z)).trans (hA.size z)) le_rfl)
  have ht := average_series hi r hJ μ 0 hm hb
  have hz (z) : move G J x (V z) 0 = sumPart G J x (V z) 0 := by
    simp only [move,axis_zero,linear_zero,zero_mul,add_zero,zero_add,sumPart]
  simp only [varianceDot,hz,mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  refine ht.congr_fun fun k => ?_
  by_cases hk : k = 0
  · subst k
    rw [connector_zero,zero_mul,zero_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [F]
  simp only [Mass.coeff,unitVector,inner_sub_right,inner_smul_right,
    (torusOperatorMode_orthonormal 1).2 hk,mul_zero,sub_zero,Character.sample,
    torusOperatorKernelCoeff,torusOperatorFourierBasis_apply]

end Critical.TwoLoop.Physical.Frozen
