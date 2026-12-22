import Critical.ContactVolumeWeighted

/-! Unweighted covariance norms contract under additional heat. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 430000

open Shield.Alarm.Mass
open Stay.Source.EndpointKernel Shield.Alarm.Mass.Force
namespace HeatBudget

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {B M J : ℝ} {X Y : Z → ℂ}
  {E : Type} [TopologicalSpace E] [CompactSpace E] [FirstCountableTopology E]
  {p q : UnitTorus → UnitTorusL2}


def sample (V : Z → UnitTorusOperator) (p : UnitTorus → UnitTorusL2) (u : Edge) :=
  probe V (p u.1) (p u.2)

def cross (V : Z → UnitTorusOperator) (p q : UnitTorus → UnitTorusL2) (a : Two) :=
  covariance μ (sample V p a.1) (sample V q a.2)

omit [IsProbabilityMeasure μ] in
theorem cross_comm (a b : Edge) :
    cross μ V p q (a,b) = cross μ V q p (b,a) := by
  simp only [cross,covariance,mul_comm]

theorem center_bound (hx : CBound X M) :
    CBound (fun z => X z - ∫ w, X w ∂μ) (M+M) := by
  refine ⟨hx.meas.sub_const _,add_nonneg hx.nonneg hx.nonneg,fun z => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hx.size z) hx.average)

theorem center_pair (hx : CBound X M) (hy : CBound Y J) :
    covariance μ X Y = ∫ z, X z * (Y z - ∫ w, Y w ∂μ) ∂μ := by
  simp_rw [mul_sub]
  rw [integral_sub (hx.product hy).integrable (hx.integrable.mul_const _),integral_mul_const]
  rfl

namespace Controlled
variable (h : Controlled V)
include h

theorem single (hp : Continuous p) (hq : Continuous q) (hu : Decreases p q)
    (hx : CBound X M) :
    (∫ a, ‖covariance μ (sample V p a) X‖ ∂ρ) ≤
      ∫ a, ‖covariance μ (sample V q a) X‖ ∂ρ := by
  have he (r : UnitTorus → UnitTorusL2) (a : Edge) :
      covariance μ (sample V r a) X =
        ∫ z, probe V (r a.1) (r a.2) z * (X z - ∫ w, X w ∂μ) ∂μ :=
    center_pair μ (h.measured _ _).choose_spec hx
  simp_rw [he]
  exact h.weighted μ (center_bound μ hx) hp hq hu

theorem cross_cont (hp : Continuous p) (hq : Continuous q) :
    Continuous (cross μ V p q) := by
  have aux {r : UnitTorus → UnitTorusL2} (hr : Continuous r)
      {f : Two → Edge} (hf : Continuous f) :
      (∃ A, ∀ e, CBound (sample V r (f e)) A) ∧
        ∀ z, Continuous fun e => sample V r (f e) z :=
    ⟨h.uniform (hr.comp hf.fst) (hr.comp hf.snd),fun z =>
      (hr.comp hf.fst).inner ((V z).continuous.comp (hr.comp hf.snd))⟩
  obtain ⟨⟨A,hA⟩,ha⟩ := aux hp continuous_fst
  obtain ⟨⟨B,hB⟩,hb⟩ := aux hq continuous_snd
  exact (bounded_mean μ ⟨A*B,fun e => (hA e).product (hB e)⟩
    (fun z => (ha z).mul (hb z))).sub
      ((bounded_mean μ ⟨A,hA⟩ ha).mul (bounded_mean μ ⟨B,hB⟩ hb))

theorem pair (hp : Continuous p) (hq : Continuous q) (hu : Decreases p q) :
    (∫ z, ‖cross μ V p p z‖ ∂Measure.prod ρ ρ) ≤
      ∫ z, ‖cross μ V q q z‖ ∂Measure.prod ρ ρ := by
  letI : SecondCountableTopology Edge := inferInstance
  letI : OpensMeasurableSpace Edge := inferInstance
  have hi {l r : UnitTorus → UnitTorusL2} (hl : Continuous l) (hr : Continuous r) :
      Integrable (fun z => ‖cross μ V l r z‖) (Measure.prod ρ ρ) :=
    (h.cross_cont μ hl hr).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply compare_axes (hi hp hp) (hi hq hp) (hi hq hq)
  · intro b
    exact h.single μ hp hq hu (X := sample V p b) (h.measured _ _).choose_spec
  · intro a
    simp_rw [cross_comm μ a]
    exact h.single μ hp hq hu (X := sample V q a) (h.measured _ _).choose_spec

end Controlled
end HeatBudget
end Critical.Trajectory.FirstContact.Contact
