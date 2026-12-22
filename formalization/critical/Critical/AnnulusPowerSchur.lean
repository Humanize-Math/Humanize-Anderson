import Critical.AnnulusPowerNorm

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highSchurFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {p r : UnitTorus → ℝ}

theorem weighted_cts16 (a : ℝ) (f : Field) :
    Continuous (fun x => weighted a x f 16) := by
  have hc : Continuous (fun z : UnitTorus × UnitTorus =>
      window a z.1 z.2 * ‖f z.2‖^16) := by unfold window; fun_prop
  simpa only [weighted,setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν) hc isCompact_univ

theorem weighted_fubini16 (hp : Integrable p ν) (ha : 0 ≤ a) (f : Field) :
    Integrable (fun x => p x * weighted a x f 16) ν ∧
    Integrable (fun y => (∫ x, p x * window a x y) * ‖f y‖^16) ν ∧
    (∫ x, p x * weighted a x f 16) =
      ∫ y, (∫ x, p x * window a x y) * ‖f y‖^16 := by
  let k (x y : UnitTorus) := p x * (window a x y * ‖f y‖^16)
  have hc : Continuous (fun z : UnitTorus × UnitTorus =>
      window a z.1 z.2 * ‖f z.2‖^16) := by unfold window; fun_prop
  have hi : Integrable (Function.uncurry k) ((ν).prod ν) := by
    refine (hp.norm.mul_prod (integrable_const (‖f‖^16))).mono' ?_ ?_
    · exact (hp.1.fst.mul hc.aestronglyMeasurable)
    filter_upwards with z
    simp only [Function.uncurry,k,norm_mul,Real.norm_of_nonneg (window_nn _ _ _),
      Real.norm_of_nonneg (show 0 ≤ ‖f z.2‖^16 by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (by positivity) (window_unit ha _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) _)
  have h₁ (x) : (∫ y, k x y) = p x * weighted a x f 16 := integral_const_mul _ _
  have h₂ (y) : (∫ x, k x y) = (∫ x, p x * window a x y) * ‖f y‖^16 := by
    unfold k
    simp_rw [←mul_assoc]
    exact integral_mul_const _ _
  constructor
  · simp_rw [← h₁]
    exact hi.integral_prod_left
  constructor
  · simp_rw [← h₂]
    exact hi.integral_prod_right
  · simp_rw [←h₁,←h₂]
    exact integral_integral_swap hi

theorem weighted_le16 (hp : Integrable p ν) (ha : 0 ≤ a) (f : Field)
    (hb : ∀ y, (∫ x, p x * window a x y) ≤ B) :
    (∫ x, p x * weighted a x f 16) ≤ B * mass16 f := by
  obtain ⟨_,hj,he⟩ := weighted_fubini16 hp ha f
  rw [he,mass16,←integral_const_mul]
  exact integral_mono hj (ci (by fun_prop)) fun y =>
    mul_le_mul_of_nonneg_right (hb y) (by positivity)

end Critical.Shield.Spatial.Quartic
