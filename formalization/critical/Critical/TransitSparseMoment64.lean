import Critical.TransitSparseFading
import Critical.TransitSparseAsymptotic
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMoment64Inst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even Spatial
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {E : Set Z} {M C : ℝ}

theorem bill_rare (hM : 0 ≤ M) (hE : MeasurableSet E)
    (he : μ.real E ≤ Real.exp (-8*M)) :
    Bound μ 64 (E.indicator (fun _ => Real.exp (M/20))) 1 := by
  apply Bound.indicator _ hE
  refine Bound.of_moment (by decide) zero_le_one aestronglyMeasurable_const (integrable_const _) ?_
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,← Measure.real,
    Real.norm_of_nonneg (Real.exp_pos _).le,one_pow]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  norm_num
  linarith

theorem bill_bound (hM : 0 ≤ M) (hE : MeasurableSet E)
    (he : μ.real E ≤ Real.exp (-8*M)) (β : ℝ) :
    Bound μ 64 (pulseBill β M E) (Real.exp (β*M/500)+1) := by
  have hh : Bound μ 64 (fun _ => Real.exp (β*M/500)) (Real.exp (β*M/500)) := by
    refine Bound.of_moment (by decide) (Real.exp_pos _).le aestronglyMeasurable_const
      (integrable_const _) ?_
    rw [integral_const,smul_eq_mul,measureReal_def,measure_univ, ENNReal.toReal_one,one_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hh.add (bill_rare hM hE he) (by decide)

theorem bill_payment (hb : 0 < β) (hC : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
      [IsProbabilityMeasure μ] {E : Set Z}, MeasurableSet E → μ.real E ≤ Real.exp (-8*M) →
      Bound μ 64 (fun z => 2*(C+1)*pulseBill β M E z) (allowance β M) := by
  have hh := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < β/2000))
  filter_upwards [hh.eventually (eventually_ge_atTop (4*(C+1))),eventually_ge_atTop (0:ℝ)]
    with M h₁ h₂ Z mZ μ hμ E hE he
  refine ((bill_bound h₂ hE he β).scale (2*(C+1))).mono ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have he' : 1 ≤ Real.exp (β*M/500) := Real.one_le_exp_iff.mpr (by positivity)
  have he'' : 4*(C+1) ≤ Real.exp (β/2000*M) := h₁
  calc
    _ ≤ 2*(C+1)*(Real.exp (β*M/500)+Real.exp (β*M/500)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left he' _) (by positivity)
    _ = 4*(C+1)*Real.exp (β*M/500) := by ring
    _ ≤ Real.exp (β/2000*M)*Real.exp (β*M/500) :=
      mul_le_mul_of_nonneg_right he'' (by positivity)
    _ = _ := by rw [← Real.exp_add,allowance]; congr 1; ring

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
