import Critical.TransitHeatFarL1

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparsePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Room
namespace Sparse

variable {μ : Measure Y} [IsFiniteMeasure μ]
  {g f : Y → ℝ} {D L ρ : ℝ} {E : Set Y}

/-- On a rare cell, both the multiplier and the two inverse legs may
depend on the same realization. No independence is needed. -/
theorem one (he : MeasurableSet E) (he' : μ.real E ≤ ρ)
    (hg : AEStronglyMeasurable g μ) (hg₀ : ∀ z, 0 ≤ g z)
    (hl : 0 ≤ L) (hl' : eLpNorm g 16 μ ≤ ENNReal.ofReal L)
    (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ z, 0 ≤ f z)
    (hd : 0 ≤ D) (hd' : eLpNorm f 16 μ ≤ ENNReal.ofReal D) :
    Integrable (fun z => g z * E.indicator f z) μ ∧
    (∫ z, g z * E.indicator f z ∂μ) ≤ L*(D*ρ^(7/8:ℝ)) := by
  have hh := Measure.restrict_le_self (μ:=μ) (s:=E)
  have hc := District.charges (hf.mono_measure hh) hd ((eLpNorm_mono_measure _ hh).trans hd')
  have hp := District.charges (hg.mono_measure hh) hl ((eLpNorm_mono_measure _ hh).trans hl')
  obtain ⟨hi,hj⟩ := District.paid (hf.mono_measure hh) (hg.mono_measure hh) hf₀ hg₀
    (by positivity) (show 0 ≤ D * (μ.restrict E).real univ ^ (7/16:ℝ) by positivity)
    hp ⟨_,hc,.of_forall fun _ => le_rfl⟩
  have hu : (fun z => g z * E.indicator f z) = E.indicator (fun z => g z * f z) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [hu,integral_indicator he]
  refine ⟨(integrable_indicator_iff he).mpr hi,hj.trans ?_⟩
  have ht : (μ.restrict E).real univ = μ.real E := by
    rw [Measure.real_def,Measure.restrict_apply_univ]; rfl
  rw [ht]
  have hr := Real.rpow_le_rpow measureReal_nonneg he' (by norm_num : (0:ℝ) ≤ 7/8)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hd) hl)
  rw [show (7/8:ℝ) = 7/16+7/16 by norm_num,Real.rpow_add' measureReal_nonneg (by norm_num)]
  exact le_of_eq (by ring)

theorem cells {ι : Type} [Fintype ι] {event : ι → Set Y}
    (he : ∀ i, MeasurableSet (event i)) (he' : ∀ i, μ.real (event i) ≤ ρ)
    (hg : AEStronglyMeasurable g μ) (hg₀ : ∀ z, 0 ≤ g z)
    (hl : 0 ≤ L) (hl' : eLpNorm g 16 μ ≤ ENNReal.ofReal L)
    {F : ι → Y → ℝ} {price : ι → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (F i) μ) (hf₀ : ∀ i z, 0 ≤ F i z)
    (hd : ∀ i, 0 ≤ price i) (hd' : ∀ i, eLpNorm (F i) 16 μ ≤ ENNReal.ofReal (price i))
    (hs : ∑ i, price i ≤ D) (hr : 0 ≤ ρ) :
    Integrable (fun z => g z * ∑ i, (event i).indicator (F i) z) μ ∧
    (∫ z, g z * ∑ i, (event i).indicator (F i) z ∂μ) ≤ L*(D*ρ^(7/8:ℝ)) := by
  have hx i := one (he i) (he' i) hg hg₀ hl hl' (hf i) (hf₀ i) (hd i) (hd' i)
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finset_sum _ (fun i _ => (hx i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (hx i).1)]
  refine (Finset.sum_le_sum (fun i _ => (hx i).2)).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) hl

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
