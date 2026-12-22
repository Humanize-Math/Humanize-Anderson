import Critical.StayPhysical
import Critical.StayPrefix

/-! No moment hypothesis is needed to form the averaged potential at
a fixed cutoff. Uniformity here is only over the sample space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Stay
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def limitNorm := y.S*(‖y.a.F y.s‖*(y.S/δ + y.S)*‖y.a.F y.s‖)

theorem bounded (x : Ω) : ‖potential y.d y.S x‖ ≤ y.limitNorm := by
  have ht := y.positive
  have hn : ‖y.G x‖ ≤ y.S/δ := (y.solve x).choose_spec.2
  have hs : ‖y.a.shortGreen y.s‖ ≤ y.S := (y.data x).short
  have hu := (norm_sub_le _ _).trans (add_le_add hn hs)
  change ‖(-(y.S:ℂ)) • (-(y.a.F y.s * (y.G x - y.a.shortGreen y.s) * y.a.F y.s))‖ ≤ _
  refine (norm_smul_le (-(y.S:ℂ)) (-(y.a.F y.s * (y.G x - y.a.shortGreen y.s) *
    y.a.F y.s))).trans ?_
  rw [norm_neg,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (norm_nonneg _))) ht.le

theorem sq_integrable (Q : ProbabilityMeasure Ω) :
    Integrable (fun x => ‖potential y.d y.S x‖^2) (Q : Measure Ω) := by
  have hm := Readout.RandomPrincipal.measurable_norm (potential y.d y.S) (potential_meas y.d y.S)
  refine (integrable_const (y.limitNorm^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (y.bounded x) 2

def source (Q : ProbabilityMeasure Ω) (G : KineticMatrix) (hG : matrixCube G (1/8))
    (h : y.a.D = (matrixHeat G hG).D) : Source Q y.d y.S where
  G := G
  cube := hG
  principal := y.principal.trans h
  square := y.sq_integrable Q

end Critical.Trajectory.FirstContact.Contact
