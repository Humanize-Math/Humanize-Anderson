import Critical.ResidualEight

/-! A spatial integral of nonnegative random variables is
controlled in L² by integrating the pointwise L² bounds. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseIntFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseIntTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual

variable {F : UnitTorus → Ω → ℝ} {a₀ : UnitTorus → ℝ}

theorem integrate (hm : Measurable (Function.uncurry F)) (hn : ∀ x z, 0 ≤ F x z)
    (hi : Integrable a₀ ν)
    (he : ∀ x, Integrable (F x) μ ∧ (∫ z, F x z ∂μ) ≤ a₀ x) :
    Integrable (fun z => ∫ x, F x z) μ ∧
      (∫ z, (∫ x, F x z) ∂μ) ≤ ∫ x, a₀ x := by
  have ht : Integrable (Function.uncurry F) (Measure.prod ν μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (he x).1,?_⟩
    refine hi.mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖∫ z, ‖F x z‖ ∂μ‖ ≤ a₀ x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [fun z => Real.norm_of_nonneg (hn x z)]
    exact (he x).2
  refine ⟨ht.integral_prod_right,?_⟩
  rw [← integral_integral_swap ht]
  exact integral_mono ht.integral_prod_left hi (fun x => (he x).2)

theorem weighted (hm : Measurable (Function.uncurry F)) (hi : Integrable a₀ ν)
    (he : ∀ x, Modulation.Energy P (F x) (a₀ x))
    {u : Ω → ℝ} (hu : Modulation.Energy P u A) :
    Integrable (fun z => u z*(∫ x, F x z)) μ ∧
      (∫ z, u z*(∫ x, F x z) ∂μ) ≤ A*(∫ x, a₀ x) := by
  simp_rw [← integral_const_mul]
  exact integrate (F := fun x z => u z*F x z)
    ((hu.meas.comp measurable_snd).mul hm) (fun x z => mul_nonneg (hu.nn z) ((he x).nn z))
    (hi.const_mul A) (fun x => hu.cross (he x))

theorem total (hm : Measurable (Function.uncurry F)) (hi : Integrable a₀ ν)
    (he : ∀ x, Modulation.Energy P (F x) (a₀ x)) :
    Modulation.Energy P (fun z => ∫ x, F x z) (∫ x, a₀ x) := by
  let G (z) := ∫ x, F x z
  have hg (z) : 0 ≤ G z := integral_nonneg (fun x => (he x).nn z)
  have hc : Measurable G := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hh := integrate (P := P) (F := fun x z => F x z*G z)
    (hm.mul (hc.comp measurable_snd)) (fun x z => mul_nonneg ((he x).nn z) (hg z))
    (hi.mul_const (∫ x, a₀ x)) (fun x => weighted hm hi he (he x))
  simp only [integral_mul_const] at hh
  refine ⟨integral_nonneg (fun x => (he x).pos),hg,hc,?_,?_⟩
  · simpa only [sq,G] using hh.1
  · simpa only [sq,G] using hh.2

end Residual

end Critical.Trajectory.FirstContact.Outer
