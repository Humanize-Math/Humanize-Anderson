import Critical.ContactFrozen

/-! The contact mass is the unsmoothed constant Fourier fieldEntry of
the frozen field multiplied by the squared radius. The other modes
retain exactly two half-heat factors. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω)

def fieldEntry (p q : Grid 4) (ω : Ω) : ℂ :=
  (y.S:ℂ) * ⟪torusOperatorMode 1 p, y.field ω (torusOperatorMode 1 q)⟫_ℂ

def mean (p q : Grid 4) := ∫ ω, y.fieldEntry p q ω ∂(Q : Measure Ω)

def leg (p : Grid 4) := freeHeatSymbol (y.S/2) (y.a.ω p)

theorem element (p q : Grid 4) (ω : Ω) :
    ⟪torusOperatorMode 1 p,potential y.d y.S ω (torusOperatorMode 1 q)⟫_ℂ =
      ((y.leg p * y.leg q:ℝ):ℂ) * y.fieldEntry p q ω := by
  rw [y.factor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,P,← half_symm,
    halfHeat_mode,halfHeat_mode,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_mul]
  unfold leg fieldEntry S
  ring

variable (b : Source Q y.d y.S)

theorem mean_entry (p q : Grid 4) :
    ⟪torusOperatorMode 1 p,b.M (torusOperatorMode 1 q)⟫_ℂ =
      ((y.leg p * y.leg q:ℝ):ℂ) * y.mean Q p q := by
  rw [b.M_apply,← integral_inner (b.integrable_apply _),mean,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => y.element p q ω)

theorem centered_entry (p q : Grid 4) (ω : Ω) :
    b.coeff p q ω = ((y.leg p * y.leg q:ℝ):ℂ) * (y.fieldEntry p q ω - y.mean Q p q) := by
  rw [Source.coeff,Source.W,ContinuousLinearMap.sub_apply,inner_sub_right,
    y.mean_entry Q b,y.element,mul_sub]

theorem diagonal_entry (p : Grid 4) :
    b.μ p = Real.exp (-y.S * y.a.ω p) * (y.mean Q p p).re := by
  rw [Source.μ,y.mean_entry Q b,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,leg,freeHeatSymbol,← Real.exp_add]
  rw [show -(y.S/2)*y.a.ω p + -(y.S/2)*y.a.ω p = -y.S*y.a.ω p by ring]

theorem scalar_entry {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (he : y.a = matrixHeat G hG) : scalarMass b = (y.mean Q 0 0).re := by
  have hz : y.a.ω 0 = 1 := by
    rw [he]
    change matrixSymbol G 0 = 1
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [scalarMass,y.diagonal_entry Q b,hz,mul_one,← mul_assoc,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_mul]

end Critical.Trajectory.FirstContact.Contact
