import Critical.TransitHeatPulse
import Critical.TransitPointCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRarePowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Backheat
variable {μ : Measure Y} {T : Y → UnitTorusOperator}

theorem Backheat.reading_bound (hk : 0 ≤ K) (hp : PulseWeight 1 K) (hs : a.S ≤ 1)
    (R : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    reading a R x ≤ K^2*‖R‖ := by
  have hb (t) : ‖pulse a t‖ ≤ K :=
    (norm_le_radially_weighted (Real.sqrt_pos.mpr a.positive) (Real.sqrt_le_one.mpr hs)
      zero_le_one t _).trans (hp a.positive hs (warm_pos a.positive)
        (by linarith only [a.positive]) le_rfl t)
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hb x.1) ((R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb x.2) (norm_nonneg _))) (norm_nonneg _) hk).trans_eq
        (by ring)))

theorem split_power (hk : 0 ≤ K) (hp : PulseWeight 1 K) (hs : a.S ≤ 1)
    {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    {bad : Set Y} (hb : MeasurableSet bad) (ht : AEStronglyMeasurable T μ)
    (he : Cost (μ.restrict bad) (fun z => ‖T z‖^2) C)
    (x : UnitTorus × UnitTorus)
    (hg : ∃ G : Y → ℝ, Cost (μ.restrict badᶜ) G D ∧
       ∀ᵐ z ∂μ.restrict badᶜ, power a (T z) x ≤ G z) :
    Cost μ (fun z => power a (T z) x) (K^2*C+D) := by
  let f z := power a (T z) x
  have hm : AEStronglyMeasurable f μ := by
    have hh : Continuous (fun R : UnitTorusOperator => reading a R x ^ 2) := by
      unfold Backheat.reading
      exact (continuous_const.mul (continuous_const.inner
        (continuous_id.clm_apply continuous_const)).norm).pow _
    simpa only [Function.comp_def, reading_sq, f] using hh.comp_aestronglyMeasurable ht
  have hn (z) : 0 ≤ f z := by unfold f; rw [← reading_sq]; positivity
  have h₀ (z) : f z ≤ (K^2)^2*‖T z‖^2 := by
    unfold f
    rw [← reading_sq,← mul_pow]
    exact pow_le_pow_left₀ (reading_nonneg _ _ _) (reading_bound a hk hp hs _ _) _
  have hi := he.1.const_mul ((K^2)^2)
  have he' : Integrable f (μ.restrict bad) :=
    hi.mono' (hm.mono_measure Measure.restrict_le_self) (.of_forall fun z =>
      (Real.norm_of_nonneg (hn z)).le.trans (h₀ z))
  obtain ⟨G,hG,hg⟩ := hg
  have hg' : Integrable f (μ.restrict badᶜ) := hG.1.mono'
    (hm.mono_measure Measure.restrict_le_self)
    (hg.mono fun z hh => (Real.norm_of_nonneg (hn z)).le.trans hh)
  have hu : Integrable f μ := by
    have h := he'.add_measure hg'
    rw [Measure.restrict_add_restrict_compl hb] at h
    exact h
  have hv := integral_mono he' hi h₀
  rw [integral_const_mul] at hv
  refine ⟨hu,?_⟩
  change (∫ z, f z ∂μ) ≤ _
  rw [← integral_add_compl hb hu]
  have hw := (integral_mono_ae hg' hG.1 hg).trans hG.2
  have hq := hv.trans (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _))
  linarith only [hq,hw,mul_nonneg (mul_nonneg (sq_nonneg K) hc) hd]


end Gauge.Shot
end Critical.Shield.Method.Vary
