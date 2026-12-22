import Critical.OuterMode

/-! Complex polynomials of degree at most two in the actual white-noise observations. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

inductive ChaosTerm : (Ω → ℂ) → Prop
  | constant (z : ℂ) : ChaosTerm (fun _ => z)
  | linear (f : RealTorusL2) : ChaosTerm (fun x => (W.evaluate f x : ℂ))
  | pair (f g : RealTorusL2) : ChaosTerm
      (fun x => (W.evaluate f x : ℂ) * (W.evaluate g x : ℂ))

def chaos : Submodule ℂ (Ω → ℂ) :=
  Submodule.span ℂ {Y | ChaosTerm W Y}

theorem chaos_const (z : ℂ) : (fun _ => z) ∈ chaos W :=
  Submodule.subset_span (ChaosTerm.constant (W := W) z)

theorem chaos_linear (f : RealTorusL2) : (fun x => (W.evaluate f x : ℂ)) ∈ chaos W :=
  Submodule.subset_span (ChaosTerm.linear (W := W) f)

theorem chaos_pair (f g : RealTorusL2) :
    (fun x => (W.evaluate f x : ℂ) * (W.evaluate g x : ℂ)) ∈ chaos W :=
  Submodule.subset_span (ChaosTerm.pair (W := W) f g)

theorem chaos_sum {I : Type*} (t : Finset I) (c : I → ℂ) (Y : I → Ω → ℂ)
    (hy : ∀ i ∈ t, Y i ∈ chaos W) : (fun x => ∑ i ∈ t, c i * Y i x) ∈ chaos W := by
  have hh : ∑ i ∈ t, c i • Y i ∈ chaos W :=
    Submodule.sum_mem _ (fun i hi => (chaos W).smul_mem _ (hy i hi))
  convert hh using 1
  ext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem chaos_measurable {Y : Ω → ℂ} (hy : Y ∈ chaos W) : Measurable Y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    change ChaosTerm W y at hy
    cases hy with
    | constant => exact measurable_const
    | linear f => exact Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate f)
    | pair f g =>
      exact (Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate f)).mul
        (Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate g))
  | zero => exact measurable_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul _ _ _ hu => exact measurable_const.mul hu

end Critical.Trajectory.FirstContact.Outer
