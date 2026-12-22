import Critical.ModulationLocal
import Critical.AlarmMaskBall
import Critical.AlarmMassPair
import Critical.TraceOverlap

/-! Passing from each localized action to the global operator
uses the packing estimate once for each derivative. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modOverlapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modOverlapTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w : ℝ} {x : UnitTorus} {b : Seed.Cover w}

theorem balls (b : Seed.Cover w) (hw : 0 < w) (hu : w ≤ 1) (u : H) :
    ∑ i, ballNorm (b.center i) (2*w) u ^ 2 ≤ 49^2*‖u‖^2 := by
  let E (i) := Shield.testing (2*w) (b.center i)
  have he (i) : ballNorm (b.center i) (2*w) u ^ 2 = TraceOverlap.mass (E i) u :=
    restrictedTorusL2_norm_sq measurableSet_closedBall u
  simp_rw [he]
  refine TraceOverlap.sum_mass E u (fun _ => measurableSet_closedBall) (fun x => ?_)
  refine le_trans ?_ ((b.overlap hw hu (show (0:ℝ) < 3 by norm_num) x).trans_eq (by norm_num))
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x ∈ E i
  · have hh : x ∈ Metric.ball (b.center i) (3*w) :=
      (show dist x (b.center i) ≤ 2*w from h).trans_lt (by linarith only [hw])
    rw [indicator_of_mem h,indicator_of_mem hh]
  · rw [indicator_of_not_mem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem Localized.norm (h : Localized b M A) (ha : 0 ≤ A) (hw : 0 < w) (hu : w ≤ 1) :
    ‖M‖ ≤ 49*A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let v := M u
  let g (j) := ballNorm (b.center j) (2*w) v
  have he : ‖v‖^2 = ‖∑ j, ⟪M (slice b j u),v⟫_ℂ‖ := by
    rw [← sum_inner,← map_sum,slice_sum]
    change ‖v‖^2 = ‖⟪v,v⟫_ℂ‖
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    change _ = ‖(‖v‖:ℂ)‖^2
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hs : ∑ j, ‖slice b j u‖*g j ≤ ‖u‖*(49*‖v‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [slice_squares]
    exact mul_le_mul_of_nonneg_left (balls b hw hu v) (sq_nonneg _)
  have hh : ‖v‖^2 ≤ A*(‖u‖*(49*‖v‖)) := by
    rw [he]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs ha))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨hl,hm⟩ := h j _ (slice_inside b j u)
    rw [← mul_assoc]
    exact (inside_inner hl).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hz
  linarith only [hh]

theorem smooth_local (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hw : 0 < w) (hu : w ≤ 1) (hr : w ≤ r) (ha : ‖M‖ ≤ A)
    (hl : ∀ j (f : H), Inside f (b.center j) w → Inside (M f) (b.center j) (2*w)) :
    SmoothAt (shift k) M r (8000000*A) := by
  have hp := (norm_nonneg _).trans ha
  have h : Localized b M A := fun j f hf => ⟨hl j f hf,M.le_of_opNorm_le ha f⟩
  have hx := h.next k hp hw.le hk
  have hy := hx.next k (by positivity) hw.le hk
  refine ⟨ha.trans (by linarith only [hp]),(hx.norm (by positivity) hw hu).trans ?_,
    (hy.norm (by positivity) hw hu).trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hr hp,mul_nonneg hw.le hp]
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hr 2) hp,
      mul_nonneg (sq_nonneg w) hp]

end Critical.Trajectory.FirstContact.Outer.Modulation
