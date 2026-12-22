import Critical.OuterMoment
import Critical.OuterRates

/-! Scale bookkeeping for an arbitrary one of the two sources. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {a : Setup Ω} {U Y : Ω → UnitTorusL2} {A B C J D : ℝ} {μ : Measure Ω}
  {f : UnitTorusL2} {b : Probe f}

structure SourceCost (a : Setup Ω) (μ : Measure Ω) (U : Ω → UnitTorusL2) (A : ℝ) : Prop where
  meas : Measurable U
  raw : Second μ U (A*a.x/a.i.ε^4)
  smooth : Second μ (fun w => (a.K (U w) : UnitTorusL2)) (A*a.x^2)
  heat : Second μ (fun w => a.heat (U w)) (A*(a.x/a.i.length^2)/a.i.ε^4)

structure ProbeCost (a : Setup Ω) (b : Probe f) (C : ℝ) : Prop where
  large : 1 ≤ C
  mul : ‖torusMultiplication b.ψ‖ ≤ C
  free : ‖a.D ⟨f,b.mem⟩‖ ≤ C
  comm : ∀ u, ‖a.bracket b (a.K u)‖ ≤ C*a.t*‖u‖

omit [MeasurableSpace Ω] in
theorem ProbeCost.apply (h : a.ProbeCost b C) (v : UnitTorusL2) :
    ‖torusMultiplication b.ψ v‖ ≤ C*‖v‖ :=
  ((torusMultiplication b.ψ).le_opNorm _).trans (mul_le_mul_of_nonneg_right h.mul (norm_nonneg _))

theorem scalar_map {z : ℂ} {s : ℝ} (h : Second μ U A) (hm : Measurable Y)
    (hz : ‖z‖ ≤ s) (hc : ∀ w, ‖Y w‖ ≤ C*‖U w‖) (hb : (s*C)^2*A ≤ B) :
    Moment μ B (fun w => z • Y w) := by
  refine moment_image h (measurable_const.smul hm) ?_ hb
  intro w
  rw [norm_smul,mul_assoc]
  exact mul_le_mul hz (hc w) (norm_nonneg _) ((norm_nonneg _).trans hz)

theorem SourceCost.linear (h : a.SourceCost μ U A) (hs : a.Small)
    (hp : a.ProbeCost b C) (ha : 0 ≤ A) (hd : C^2*A ≤ D)
    {z : ℂ} (hz : ‖z‖ ≤ a.g) :
    Moment μ (a.costE D) (fun w => z • (b.mul (a.K (U w)):UnitTorusL2)) := by
  refine scalar_map h.smooth ((torusMultiplication b.ψ).continuous.measurable.comp
    ((K_meas (a := a)).comp h.meas)) hz (fun _ => hp.apply _) ?_
  rw [show (a.g*C)^2*(A*a.x^2) = C^2*A*(a.g^2*a.x^2) by ring]
  exact mul_le_mul hd hs.corrector (by positivity) (le_trans (by positivity) hd)

theorem SourceCost.commutator (h : a.SourceCost μ U A) (hs : a.Small)
    (hp : a.ProbeCost b C) (ha : 0 ≤ A) (hd : C^2*A ≤ D)
    {z : ℂ} (hz : ‖z‖ ≤ a.g) :
    Moment μ (a.costD D) (fun w => z • a.bracket b (a.K (U w))) := by
  refine scalar_map h.raw ((bracket_meas b hp.comm).comp h.meas) hz
    (fun w => hp.comm _) ?_
  have hx := hs.one_le
  have hp' : a.g^2*a.t^2*a.x ≤ a.g^(43/8:ℝ) :=
    (mul_le_mul_of_nonneg_left (show a.x ≤ a.x^2 by nlinarith) (by positivity)).trans hs.comm
  rw [show (a.g*(C*a.t))^2*(A*a.x/a.i.ε^4) =
    (C^2*A)*(a.g^2*a.t^2*a.x)/a.i.ε^4 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hd hp' (by positivity) (le_trans (by positivity) hd)) (by positivity)

theorem SourceCost.cooled (h : a.SourceCost μ U A) (hs : a.Small)
    (hp : a.ProbeCost b C) (ha : 0 ≤ A) (hd : C^2*A ≤ D)
    {z : ℂ} (hz : ‖z‖ ≤ a.g) :
    Moment μ (a.costD D) (fun w => z • torusMultiplication b.ψ (a.heat (U w))) := by
  refine scalar_map h.heat ((torusMultiplication b.ψ).continuous.measurable.comp
    (a.heat.continuous.measurable.comp h.meas)) hz (fun _ => hp.apply _) ?_
  have hx := hs.positive
  rw [show (a.g*C)^2*(A*(a.x/a.i.length^2)/a.i.ε^4) =
    (C^2*A)*(a.g^2*(a.x/a.i.length^2))/a.i.ε^4 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hd hs.heat (by positivity) (le_trans (by positivity) hd)) (by positivity)

theorem SourceCost.renorm (h : a.SourceCost μ U A) (hs : a.Small)
    (hp : a.ProbeCost b C) (ha : 0 ≤ A) (hd : J^2*C^2*A ≤ D)
    {z : ℂ} (hz : ‖z‖ ≤ a.g^3*(J/a.i.ε^2)) :
    Moment μ (a.costD D) (fun w => z • (b.mul (a.K (U w)):UnitTorusL2)) := by
  refine scalar_map h.smooth ((torusMultiplication b.ψ).continuous.measurable.comp
    ((K_meas (a := a)).comp h.meas)) hz (fun _ => hp.apply _) ?_
  rw [show (a.g^3*(J/a.i.ε^2)*C)^2*(A*a.x^2) =
    (J^2*C^2*A)*(a.g^6*a.x^2)/a.i.ε^4 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hd hs.product (by positivity) (le_trans (by positivity) hd)) (by positivity)

end Critical.Trajectory.FirstContact.Outer.Setup
