import Critical.BornWeight

/-! A spatial density for the square of a perturbation applied
to a test function. The density and test may be fully correlated. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance densityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}


structure Small (P : ProbabilityMeasure Ω) (D : UnitTorus → Ω → ℝ) (a : ℝ) : Prop where
  positive : 0 ≤ a
  meas : Measurable (Function.uncurry D)
  nonneg : ∀ y z, 0 ≤ D y z
  int : ∀ y, Integrable (fun z => D y z^2) (P : Measure Ω)
  bound : ∀ y, (∫ z, D y z^2 ∂(P : Measure Ω)) ≤ a^2

structure Bounds (D : UnitTorus → Ω → ℝ) (T : Ω → UnitTorusOperator) : Prop where
  meas : ∀ u, Measurable (fun z => T z u)
  action : ∀ z (f : UnitTorusL2), ‖T z f‖^2 ≤ ∫ y, D y z*‖f y‖^2

theorem polynomial_ae (t : Finset (Grid 4)) (z : Grid 4 → ℂ) :
    ⇑(∑ k ∈ t, z k • torusOperatorMode 1 k) =ᵐ[(volume : Measure UnitTorus)]
      fun y => ∑ k ∈ t, torusOperatorModeFn 1 k y * z k := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    filter_upwards [ih,torusOperatorMode_coe (L := 1) k,
      Lp.coeFn_smul (z k) (torusOperatorMode 1 k),
      Lp.coeFn_add (z k • torusOperatorMode 1 k) (∑ i ∈ t, z i • torusOperatorMode 1 i)]
      with y h h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h,h₂,Pi.smul_apply,h₁,smul_eq_mul,mul_comm (z k)]


theorem Small.energy (h : Small P D a) {G : UnitTorus → Ω → ℂ}
    (hm : Measurable (Function.uncurry G)) (hx : ∀ y, LinearTest W (G y))
    (hi : Integrable (fun p : UnitTorus × Ω => ‖G p.1 p.2‖^2) (Measure.prod ν μ)) :
    Integrable (fun z => ∫ y, D y z*‖G y z‖^2) μ ∧
    (∫ z, (∫ y, D y z*‖G y z‖^2) ∂μ) ≤ 3*a*(∫ z, (∫ y, ‖G y z‖^2) ∂μ) := by
  let H := fun y z => D y z*‖G y z‖^2
  have hh : Measurable (Function.uncurry H) := h.meas.mul (hm.norm.pow_const _)
  have he (y) := (hx y).weight h.positive (show Measurable (D y) from h.meas.comp (measurable_const.prodMk measurable_id))
    (h.nonneg y) (h.int y) (h.bound y)
  have ht : Integrable (Function.uncurry H) (Measure.prod ν μ) := by
    refine (integrable_prod_iff hh.aestronglyMeasurable).mpr
      ⟨.of_forall fun y => (he y).1,?_⟩
    refine (hi.integral_prod_left.const_mul (3*a)).mono'
      hh.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖∫ x, ‖H y x‖ ∂μ‖ ≤ 3*a*∫ x, ‖G y x‖^2 ∂μ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [fun x => Real.norm_of_nonneg (show 0 ≤ H y x from
      mul_nonneg (h.nonneg y x) (sq_nonneg _))]
    exact (he y).2
  refine ⟨ht.integral_prod_right,?_⟩
  change (∫ z, (∫ y, H y z) ∂μ) ≤ _
  rw [← integral_integral_swap ht]
  refine (integral_mono ht.integral_prod_left (hi.integral_prod_left.const_mul (3*a))
    (fun y => (he y).2)).trans_eq ?_
  change (∫ y, 3*a * ∫ z, ‖G y z‖^2 ∂μ) = _
  rw [integral_const_mul,integral_integral_swap hi]

end Density
end Critical.Trajectory.FirstContact.Outer
