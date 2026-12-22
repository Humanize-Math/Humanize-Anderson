import PaperAlignment.CommonPhiBornTrial
import PaperAlignment.CommonPhiBornExposure

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
open Shield.Prescribed

theorem priced_bounded (g : ℝ)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (ha : amplitudeSq i y.S g ≤ 1)
    {T : UnitTorusOperator} (hd : ‖T‖ ≤ C) :
    Measurable (fun z => T (bornTrial φ W i h y.S g z)) ∧
    Stay.Second μ (fun z => T (bornTrial φ W i h y.S g z))
      ((2+6*energyPrice φ)*C^2) := by
  let D := fun (_:UnitTorus) (_:Ω) => C^2
  have hh : Density.Small P D (C^2) :=
    ⟨sq_nonneg _,measurable_const,fun _ _ => sq_nonneg _,fun _ => integrable_const ((C^2)^2),
      fun _ => by simp [D]⟩
  have ht : Density.Bounds D (fun _ => T) := by
    refine ⟨fun _ => measurable_const,fun z f => ?_⟩
    unfold D
    rw [integral_const_mul,complexL2_integral_norm_sq,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le hd f) 2
  simp_rw [bornTrial_eq φ W i y h hy]
  exact priced_test φ W i y g h hy hi ha ⟨D,hh,ht⟩

theorem priced_shift (g : ℝ)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (ha : amplitudeSq i y.S g ≤ 1)
    {D : KineticMatrix} (hD : matrixCube D (1/8))
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ l j, |D l j - Q l j| ≤ e) :
    let T := (y.S:ℂ) • Exposure.screenShift hD h y.s
    Measurable (fun z => T (bornTrial φ W i h y.S g z)) ∧
    Stay.Second μ (fun z => T (bornTrial φ W i h y.S g z))
      ((2+6*energyPrice φ)*(128*e)^2) := by
  intro T
  refine priced_bounded φ W i y g h hy hi ha ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖(y.S:ℂ) • Exposure.screenShift hD h y.s f‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
  refine (mul_le_mul_of_nonneg_left ((Exposure.screenShift hD h y.s).le_opNorm f)
    y.positive.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (Exposure.shift_price h he hd) (norm_nonneg _)

end Critical.Trajectory.FirstContact.Outer
