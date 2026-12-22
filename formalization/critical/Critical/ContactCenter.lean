import Critical.ContactFourier

/-! Move the two outer Fourier multipliers past the weak expectation.
Taking the mean after applying an operator to a vector avoids an
operator-norm separability hypothesis. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

def unsmoothed : Modes.Sample Ω where
  ref := y.b.ref
  V ω := -(y.G ω - y.a.shortGreen y.s)
  meas u := by
    have he : Continuous (fun X : UnitTorusOperator => (-(X - y.a.shortGreen y.s)) u) :=
      (continuous_id.sub continuous_const).neg.clm_apply continuous_const
    exact he.measurable.comp y.measurable
  symm ω u v := by
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_neg_left,
      inner_neg_right,inner_sub_left,inner_sub_right,
      y.a.sym_screen y.s y.b y.G y.inverse,y.a.sym_short]

theorem raw_bound (ω : Ω) :
    ‖potential y.unsmoothed y.S ω‖ ≤ y.S*(y.S/δ + y.S) := by
  have ht := y.positive
  have hn : ‖y.G ω‖ ≤ y.S/δ := (y.solve ω).choose_spec.2
  have hs : ‖y.a.shortGreen y.s‖ ≤ y.S := (y.data ω).short
  change ‖(-(y.S:ℂ)) • (-(y.G ω - y.a.shortGreen y.s))‖ ≤ _
  refine (norm_smul_le (-(y.S:ℂ)) (-(y.G ω - y.a.shortGreen y.s))).trans ?_
  rw [norm_neg,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hn hs)) ht.le

def rawSource : Source Q y.unsmoothed y.S where
  G := b.G
  cube := b.cube
  principal := b.principal
  square := by
    have hm := Readout.RandomPrincipal.measurable_norm (potential y.unsmoothed y.S)
      (potential_meas y.unsmoothed y.S)
    refine (integrable_const ((y.S*(y.S/δ + y.S))^2)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (y.raw_bound x) 2

theorem raw_factor (ω : Ω) :
    potential y.d y.S ω = y.a.F y.s * potential y.unsmoothed y.S ω * y.a.F y.s := by
  let F := y.a.F y.s
  let R := y.G ω - y.a.shortGreen y.s
  change (-(y.S:ℂ)) • (-(F * R * F)) = F * ((-(y.S:ℂ)) • (-R)) * F
  rw [mul_smul_comm,smul_mul_assoc,mul_neg,neg_mul]

theorem mean_factor : b.M = y.a.F y.s * (y.rawSource Q b).M * y.a.F y.s := by
  ext u : 1
  let F := y.a.F y.s
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    b.M_apply,(y.rawSource Q b).M_apply,
    ← F.integral_comp_comm ((y.rawSource Q b).integrable_apply (F u))]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [y.raw_factor]; rfl)

theorem fluctuation_factor (ω : Ω) :
    b.W ω = y.a.F y.s * (y.rawSource Q b).W ω * y.a.F y.s := by
  rw [Source.W,Source.W,y.raw_factor,y.mean_factor Q b,mul_sub,sub_mul]

end Critical.Trajectory.FirstContact.Contact
