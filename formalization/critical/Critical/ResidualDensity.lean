import Critical.ResidualIntegral

/-! Fourth moment control on a random density is enough to
pay for its action on the correlated trial state. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseWeightTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {W} {D₀ : UnitTorus → Ω → ℝ} {F : UnitTorus → Ω → ℂ}

structure Weight (P : ProbabilityMeasure Ω) (D : UnitTorus → Ω → ℝ) (a : ℝ) : Prop where
  positive : 0 ≤ a
  meas : Measurable (Function.uncurry D)
  nonneg : ∀ x z, 0 ≤ D x z
  moment : ∀ x, Modulation.Energy P (fun z => D x z^2) (a^2)

theorem Weight.point (h : Weight P D₀ a) (x : UnitTorus)
    (hx : LinearTest W X) (hm : Measurable X) :
    Modulation.Energy P (fun z => D₀ x z*‖X z‖^2) (16*a*(∫ z, ‖X z‖^2 ∂μ)) := by
  let c := ∫ z, ‖X z‖^2 ∂μ
  have hc : 0 ≤ c := integral_nonneg (fun _ => sq_nonneg _)
  have he : Modulation.Energy P (fun z => (‖X z‖^2)^2) (256*c^2) :=
    ⟨by positivity,fun _ => sq_nonneg _,(hm.norm.pow_const _).pow_const _,
      hx.eight.1,hx.eight.2⟩
  have ha := h.positive
  have hh := (h.moment x).cross he
  have hd : Measurable (D₀ x) := h.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨mul_nonneg (by positivity) hc,fun z => mul_nonneg (h.nonneg x z) (sq_nonneg _),
    hd.mul (hm.norm.pow_const _),?_,?_⟩
  · simp only [mul_pow]; exact hh.1
  · simp only [mul_pow]; exact hh.2.trans_eq (by unfold c;ring)

theorem Weight.total (h : Weight P D₀ a)
    (hm : Measurable (Function.uncurry F)) (hx : ∀ y, LinearTest W (F y))
    (hi : Integrable (fun p : UnitTorus × Ω => ‖F p.1 p.2‖^2) (Measure.prod ν μ)) :
    Modulation.Energy P (fun z => ∫ y, D₀ y z*‖F y z‖^2) (16*a*(∫ z, (∫ y, ‖F y z‖^2) ∂μ)) := by
  have ht := Residual.total (F := fun y z => D₀ y z*‖F y z‖^2)
    (h.meas.mul (hm.norm.pow_const 2)) (hi.integral_prod_left.const_mul (16*a))
    (fun y => h.point y (hx y) (hm.comp (measurable_const.prodMk measurable_id)))
  change Modulation.Energy P _ (∫ y, 16*a*(∫ z, ‖F y z‖^2 ∂μ)) at ht
  rw [integral_const_mul,integral_integral_swap hi] at ht
  exact ht

theorem Weight.base (h : Weight P D₀ a) (x : UnitTorus) : Modulation.Energy P (D₀ x) a := by
  have hm : Measurable (D₀ x) := h.meas.comp (measurable_const.prodMk measurable_id)
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  have hh := hc.cross (h.moment x)
  simp only [one_mul] at hh
  exact ⟨h.positive,h.nonneg x,hm,hh.1,hh.2⟩

end Residual

end Critical.Trajectory.FirstContact.Outer
