import Critical.ContactVolumeVariance

/-! A sharper coefficient bound with a full heat square from the
absolute second spatial cumulant. No fourth-order estimate is used. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000


variable {Ω : Type} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S : ℝ}

private theorem mode_cont (p : Grid 4) : Continuous (torusOperatorModeFn 1 p) := by
  convert (torusFourierMonomial (L := 1) p).continuous using 1
  funext z
  simp [torusOperatorModeFn,torusFourierMonomial]

private theorem conj_meas : Measurable (conj : ℂ → ℂ) :=
  Complex.continuous_conj.measurable

private theorem leg_meas (a : Source Q d S) (c : ℝ) (p q : Grid 4) :
    Measurable (leg a c p q) :=
  measurable_const.mul ((conj_meas.comp ((mode_cont p).measurable.comp measurable_fst)).mul
    ((mode_cont q).measurable.comp measurable_snd))

private theorem leg_norm (a : Source Q d S) (c : ℝ) (p q : Grid 4) (z : Edge) :
    ‖leg a c p q z‖ = pairWeight c S a.G p * pairWeight c S a.G q := by
  have hn (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [leg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold pairWeight; positivity),
    norm_mul,Complex.norm_conj,hn,hn,one_mul,mul_one]


private theorem two_test (a : Source Q d S) (c : ℝ) (p q : Grid 4) :
    Measurable (two (leg a c p q) (leg a c p q)) := by
  have hm := leg_meas a c p q
  exact (conj_meas.comp (hm.comp measurable_fst)).mul (hm.comp measurable_snd)


variable (ν : Measure Edge)

private theorem two_tensor [SFinite ν] (f h r s : Edge → ℂ) :
    (∫ z, two f h z * two r s z ∂ν.prod ν) =
    conj (∫ z, f z * r z ∂ν) * (∫ z, h z * s z ∂ν) := by
  rw [← integral_conj,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [two,map_mul]
  ring


section Fubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ρ : Measure Y} [SFinite μ] [SFinite ρ]
  {m : Y → ℂ} {U : X → Y → ℂ} {H : ℝ}

private theorem swap (hm : Measurable m) (hb : ∀ y, ‖m y‖ ≤ H)
    (hu : Integrable (Function.uncurry U) (μ.prod ρ)) :
    (∫ x, ∫ y, m y * U x y ∂ρ ∂μ) = ∫ y, m y * (∫ x, U x y ∂μ) ∂ρ := by
  have hi : Integrable (Function.uncurry (fun x y => m y * U x y)) (μ.prod ρ) := by
    refine (hu.norm.const_mul H).mono'
      (((hm.comp measurable_snd).aestronglyMeasurable.mul hu.1)) ?_
    filter_upwards with z
    change ‖m z.2 * U z.1 z.2‖ ≤ H*‖U z.1 z.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb z.2) (norm_nonneg _)
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul]


end Fubini

theorem heat_square (a : Source Q d S) (c : ℝ) (p q : Grid 4) (V : Ω → Edge → ℂ)
    [SFinite ν] (hi : Regular ν Q V)
    (hrepr : ∀ x, a.coeff p q x = ∫ z, leg a c p q z * V x z ∂ν) :
    (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) ≤
      (pairWeight c S a.G p * pairWeight c S a.G q)^2 * (∫ z, ‖cov Q V z‖ ∂ν.prod ν) := by
  let m := two (leg a c p q) (leg a c p q)
  have hm := two_test a c p q
  let H := (pairWeight c S a.G p * pairWeight c S a.G q)^2
  have hb (z) : ‖m z‖ ≤ H := by
    unfold m H
    rw [two,norm_mul,Complex.norm_conj,leg_norm,leg_norm,sq]
  have he : Complex.ofReal (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) =
      ∫ z, m z * cov Q V z ∂ν.prod ν := by
    unfold m cov
    rw [← integral_complex_ofReal,← swap hm hb hi.covariance]
    apply integral_congr_ae
    filter_upwards with x
    rw [two_tensor,← hrepr,Complex.ofReal_pow]
    exact (Complex.conj_mul' _).symm
  have hf : Integrable (cov Q V) (ν.prod ν) := hi.covariance.integral_prod_right
  rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),← Complex.norm_real,
    he,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hf.norm.const_mul H) (.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))

end Critical.Stay.Source.EndpointKernel

namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open HeatBudget Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ g : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  (ha : y.a = matrixHeat b.G b.cube) (hc : Controlled y.field)

local notation "μ" => (Q : Measure Ω)

include ha hc in
theorem coefficient_square (r : Rates)
    (hp : (∫ z, ‖tensor (I := Fin 2) μ y.field (-y.s) z‖) ≤ r.L*g^2/2)
    (k : Grid 4) :
    (∫ z, ‖b.coeff k 0 z‖^2 ∂μ) ≤
      Real.exp (-(y.S/2)*(y.a.ω k + 1)) * (y.S^2*(r.L*g^2/2)) := by
  let F := y.density Q b r.upper
  have he : (∫ z, ‖cov Q F z‖ ∂endpointVolume.prod endpointVolume) ≤ y.S^2*(r.L*g^2/2) := by
    unfold F
    rw [y.origin_eq Q b]
    exact (y.physical_covariance b.cube ha Q hc).trans
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have hz : matrixSymbol b.G 0 = 1 := by simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have hh := heat_square endpointVolume b r.c k 0 F (y.density_regular Q b r.upper)
    (y.coefficient Q b r.upper ha k 0)
  have hw : (pairWeight r.c y.S b.G k * pairWeight r.c y.S b.G 0)^2 =
      Real.exp (-(y.S/2)*(y.a.ω k + 1)) := by
    rw [pairWeight,pairWeight,hz,ha,sq,← Real.exp_add,← Real.exp_add]
    change Real.exp _ = Real.exp (-(y.S/2)*(matrixSymbol b.G k + 1))
    change Real.exp (- (1/4) * y.S * matrixSymbol b.G k + - (1/4) * y.S * 1 +
      (- (1/4)*y.S*matrixSymbol b.G k + - (1/4)*y.S*1)) = _
    congr 1
    ring
  rw [hw] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)


end Critical.Trajectory.FirstContact.Contact
