import PaperAlignment.CommonModeLaw
import Critical.SeedVolume

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


def sectionFee (T U V : ℝ) (p : Pair) :=
  if dist p.1 p.2 < T then U else V

theorem fee_inside {T U V : ℝ} (ht : 0 < T) (hu' : 0 ≤ U) (hv : 0 ≤ V) :
    Integrable (sectionFee T U V) ρ ∧
    (∫ p, sectionFee T U V p ∂ρ) ≤ (2*T)^4*U + V := by
  let f := sectionFee T U V
  have hm : Measurable f := measurable_const.ite
    (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const) measurable_const
  have hi : Integrable f ρ := by
    refine .mono' (integrable_const (U+V)) hm.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold f sectionFee
    rw [Real.norm_eq_abs]
    split
    · rw [abs_of_nonneg hu'];exact le_add_of_nonneg_right hv
    · rw [abs_of_nonneg hv];exact le_add_of_nonneg_left hu'
  refine ⟨hi,?_⟩
  rw [integral_prod f hi]
  refine (integral_mono hi.integral_prod_left (integrable_const ((2*T)^4*U+V))
    (fun x => ?_)).trans_eq (by simp)
  have he (y : UnitTorus) : f (x,y) = (Metric.ball x T).indicator (fun _ => U) y +
      (Metric.ball x T)ᶜ.indicator (fun _ => V) y := by
    by_cases h : y ∈ Metric.ball x T
    · rw [indicator_of_mem h,indicator_of_not_mem (not_mem_compl_iff.mpr h),add_zero]
      exact if_pos (by rw [dist_comm]; exact h : dist x y < T)
    rw [indicator_of_not_mem h,indicator_of_mem (show y ∈ (Metric.ball x T)ᶜ from h),zero_add]
    exact if_neg (by rw [dist_comm]; exact h : ¬dist x y < T)
  simp_rw [he]
  have hb : MeasurableSet (Metric.ball x T) := Metric.isOpen_ball.measurableSet
  rw [integral_add ((integrable_const U).indicator hb) ((integrable_const V).indicator hb.compl),
    integral_indicator hb,integral_indicator hb.compl,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  have h₀ : (volume : Measure UnitTorus).real (Metric.ball x T)ᶜ ≤ 1 := by
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  exact add_le_add (mul_le_mul_of_nonneg_right (ball_upper _ ht) hu')
    (mul_le_of_le_one_left hv h₀)


end Comparison
end Critical.Shield.Reset
