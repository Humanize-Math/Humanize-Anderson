import Critical.TangentThermalWeight

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance thermalMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thermalMomentVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
def mass (a : Fn) := ∫ x, Real.exp (a x)^2 ∂μ₀

theorem mass_nn (a : Fn) : 0 ≤ mass a :=
  integral_nonneg fun _ => sq_nonneg _

def tilted := (ν₂).withDensity (fun p => ENNReal.ofReal (fee a b p))

instance tilted_finite (a b : Fn) : IsFiniteMeasure (tilted a b) :=
  isFiniteMeasure_withDensity_ofReal ((fee_cont a b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem averaging (G : Ends → ℝ) :
    (∫ p, G p ∂tilted a b) = ∫ p, fee a b p * G p ∂ν₂ := by
  rw [tilted,integral_withDensity_eq_integral_toReal_smul (fee_cont a b).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (fee_nn _ _ _)]

theorem volume_eq : (tilted a b).real univ = mass a * mass b := by
  have he := averaging a b (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at he
  rw [he]
  unfold fee
  exact integral_prod_mul (fun x => Real.exp (a x)^2) (fun y => Real.exp (b y)^2)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y c : ℝ} {M : Z → Op}

/-- The moment remains at its input exponent. Its spatial loss is the
square root of the product of the two damped volumes. -/
theorem moment (hp : p ≠ 0) (hT : StronglyMeasurable M) (hc : 0 ≤ c) (hy : 0 ≤ Y)
    (hb : ∀ u, Bound μ (2*p) (fun z => c * ‖physicalHeatSmoothedKernel ht (M z) u‖) Y) :
    Bound μ (2*p) (fun z => c * Real.sqrt (energy ht (M z) a b))
      (Real.sqrt (mass a * mass b) * Y) := by
  let F : Z × Ends → ℝ := fun z => c * ‖physicalHeatSmoothedKernel ht (M z.1) z.2‖
  have hm : StronglyMeasurable F := by
    have hu : StronglyMeasurable (fun z : Z × Ends => (M z.1,z.2)) :=
      (hT.comp_measurable measurable_fst).prodMk measurable_snd.stronglyMeasurable
    have h₀ : Continuous (fun z : Op × Ends => c * ‖physicalHeatSmoothedKernel ht z.1 z.2‖) := by
      have hh := continuous_physicalHeatVector (L:=1) ht
      exact continuous_const.mul (((hh.comp continuous_snd.fst).inner
        (continuous_fst.clm_apply (hh.comp continuous_snd.snd))).norm)
    have hz := h₀.comp_stronglyMeasurable hu
    simp only [Function.comp_def] at hz
    exact hz
  have hx : ∀ u, Bound μ (2*p) (fun z => F (z,u)) Y := by
    intro u
    exact hb u
  have he := Bound.rms (F:=F) (μ:=μ) (ρ:=tilted a b) hp hy hm.aestronglyMeasurable hx
  have h₀ (z : Z) : Real.sqrt (∫ u, ‖F (z,u)‖^2 ∂tilted a b) =
      c * Real.sqrt (energy ht (M z) a b) := by
    rw [averaging]
    simp only [F,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),mul_pow]
    simp_rw [mul_left_comm (fee a b _) (c^2)]
    rw [integral_const_mul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
    rfl
  simp only [volume_eq,h₀] at he
  exact he

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
