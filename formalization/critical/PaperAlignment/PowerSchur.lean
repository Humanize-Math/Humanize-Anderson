import PaperAlignment.PowerDrop

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenSchurFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Powers Moment
variable (d : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {p r : UnitTorus → ℝ}

theorem weighted_ctsEven (a : ℝ) (f : Field) :
    Continuous (fun x => weighted a x f (order d)) := by
  have hc : Continuous (fun z : UnitTorus × UnitTorus =>
      window a z.1 z.2 * ‖f z.2‖^(order d)) := by unfold window; fun_prop
  simpa only [weighted,setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν) hc isCompact_univ

theorem weighted_fubiniEven (hp : Integrable p ν) (ha : 0 ≤ a) (f : Field) :
    Integrable (fun x => p x * weighted a x f (order d)) ν ∧
    Integrable (fun y => (∫ x, p x * window a x y) * ‖f y‖^(order d)) ν ∧
    (∫ x, p x * weighted a x f (order d)) =
      ∫ y, (∫ x, p x * window a x y) * ‖f y‖^(order d) := by
  let k (x y : UnitTorus) := p x * (window a x y * ‖f y‖^(order d))
  have hc : Continuous (fun z : UnitTorus × UnitTorus =>
      window a z.1 z.2 * ‖f z.2‖^(order d)) := by unfold window; fun_prop
  have hi : Integrable (Function.uncurry k) ((ν).prod ν) := by
    refine (hp.norm.mul_prod (integrable_const (‖f‖^(order d)))).mono' ?_ ?_
    · exact (hp.1.fst.mul hc.aestronglyMeasurable)
    filter_upwards with z
    simp only [Function.uncurry,k,norm_mul,Real.norm_of_nonneg (window_nn _ _ _),
      Real.norm_of_nonneg (show 0 ≤ ‖f z.2‖^(order d) by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (by positivity) (window_unit ha _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) _)
  have h₁ (x) : (∫ y, k x y) = p x * weighted a x f (order d) := integral_const_mul _ _
  have h₂ (y) : (∫ x, k x y) = (∫ x, p x * window a x y) * ‖f y‖^(order d) := by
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

theorem weighted_leEven (hp : Integrable p ν) (ha : 0 ≤ a) (f : Field)
    (hb : ∀ y, (∫ x, p x * window a x y) ≤ B) :
    (∫ x, p x * weighted a x f (order d)) ≤ B * massP (order d) f := by
  obtain ⟨_,hj,he⟩ := weighted_fubiniEven d hp ha f
  rw [he,massP,←integral_const_mul]
  exact integral_mono hj (ci (by fun_prop)) fun y =>
    mul_le_mul_of_nonneg_right (hb y) (by positivity)
open private sumQ sumQ_expand sumQ_lower from PaperAlignment.PowerConvex

/-- Jensen on the exponential window, including any deficit of normalizing mass. -/
theorem weighted_even (a : ℝ) (x : UnitTorus) (f : Field)
    (hB : 0 < B) (hb : (∫ z, window a x z) ≤ B) :
    (weighted a x f 2)^(d+2) ≤ B^(d+1)*weighted a x f (order d) := by
  let b := weighted a x f 2
  have hn : 0 ≤ b := weighted_nn _ _ _ _
  have hw : Continuous (window a x) := by unfold window; fun_prop
  have h : ∀ z, ((d+2:ℝ)*b^(d+1)*B)*(window a x z*‖f z‖^2) ≤
      ((d+1:ℝ)*b^(d+2))*window a x z + B^(d+2)*(window a x z*‖f z‖^(order d)) := by
    intro z
    have hu : 0 ≤ sumQ (B*‖f z‖^2) b d :=
      (show 0 ≤ (B*‖f z‖^2)^d by positivity).trans (sumQ_lower (by positivity) hn d)
    have hv := mul_nonneg (sq_nonneg (B*‖f z‖^2-b)) hu
    rw [←sumQ_expand,mul_pow] at hv
    rw [order,pow_mul]
    rw [pow_succ b (d+1)] at hv ⊢
    linarith only [mul_nonneg (window_nn a x z) hv]
  have hh := integral_mono (μ := ν) (ci (by fun_prop)) (ci (by fun_prop)) h
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  change (d+2:ℝ)*b^(d+1)*B*b ≤
    ((d+1:ℝ)*b^(d+2))*(∫ z, window a x z) + B^(d+2)*weighted a x f (order d) at hh
  refine le_of_mul_le_mul_left ?_ hB
  change B * b^(d+2) ≤ _
  have hu := mul_le_mul_of_nonneg_left hb (show 0 ≤ (d+1:ℝ)*b^(d+2) by positivity)
  rw [pow_succ B (d+1)] at hh
  rw [pow_succ b (d+1)] at hh hu ⊢
  linarith only [hh,hu]

end Critical.Shield.Spatial.Quartic
