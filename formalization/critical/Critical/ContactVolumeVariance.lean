import Critical.ContactVolumeMean
import Critical.ContactOriginBounds

/-! The two low-order endpoint integrals suffice for the mean and
the pair. No weight, derivative or pointwise sign condition is used. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open HeatBudget Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ g U : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube) (h : Covariant Q y.unsmoothed)
  (hc : Controlled y.field)

local notation "μ" => (Q : Measure Ω)
local notation "ρ" => (endpointVolume.prod endpointVolume)

theorem variance_lower (hs : y.S ≤ Real.log 2) :
    y.scalarVariance Q ≤ 2*(Real.exp ((2*(1/4:ℝ)-1)*y.S)^2 * y.scalarVariance Q) := by
  have he : Real.exp ((2*(1/4:ℝ)-1)*y.S)^2 = (Real.exp y.S)⁻¹ := by
    rw [sq,← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  rw [he,← mul_assoc]
  apply le_mul_of_one_le_left (integral_nonneg (fun _ => sq_nonneg _))
  rw [← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
  exact (Real.exp_le_exp.mpr hs).trans_eq (Real.exp_log (by norm_num))

include ha h hc in
theorem pair_payment (r : Rates) (hs : y.S ≤ Real.log 2)
    (hp : (∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖) ≤ r.L*g^2/2) :
    ProbabilityTheory.variance (Shield.Alarm.Kernel.constant y.field) μ ≤ r.L*g^2 ∧
    pairDeficit Q (y.originDensity Q r.upper) ≤ r.L*g^2*y.S^2 := by
  let F := y.density Q b r.upper
  have hr := y.density_regular Q b r.upper
  have he : (∫ z, ‖cov Q F z‖ ∂ρ) ≤ y.S^2*(r.L*g^2/2) := by
    unfold F
    rw [y.origin_eq Q b]
    exact (y.physical_covariance b.cube ha Q hc).trans
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have hi := (y.density_stationary Q b r.upper h).signed_price hr
  rw [y.signed_covariance Q b r.upper ha] at hi
  have hn : 0 ≤ pairDeficit Q F :=
    integral_nonneg fun _ => integral_nonneg fun _ => deficit_nonneg _
  have hm : 0 ≤ y.scalarVariance Q := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 ≤ Real.exp ((2*r.c-1)*y.S)^2*y.scalarVariance Q := by positivity
  change (∫ z, ‖cov Q F z‖ ∂ρ) =
    Real.exp ((2*r.c-1)*y.S)^2*y.scalarVariance Q + pairDeficit Q F at hi
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos y.positive)
    rw [← y.scalar_variance_eq Q]
    have hv : y.scalarVariance Q ≤ 2*(Real.exp ((2*r.c-1)*y.S)^2*y.scalarVariance Q) :=
      y.variance_lower Q hs
    linarith only [hv,he,hi,hn]
  · rw [← y.origin_eq Q b]
    change pairDeficit Q F ≤ _
    linarith only [hd,he,hi,hn]

end Critical.Trajectory.FirstContact.Contact
