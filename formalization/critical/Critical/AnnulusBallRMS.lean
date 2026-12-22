import Critical.AnnulusBallHeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallRMSInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)

local instance annulusBallRMSVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


open Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {t R : ℝ} {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → Op}
open Metric

theorem window_rms {p : ℕ} (hp : p ≠ 0) (ht : 0 < t) (hT : StronglyMeasurable T)
    (x : UnitTorus) (hR : 0 < R) {Y c : ℝ} (hy : 0 ≤ Y) (hc : 0 ≤ c)
    (hb : ∀ u, Bound μ (2*p) (fun z => c * ‖physicalHeatSmoothedKernel ht (T z) u‖) Y) :
    Bound μ (2*p) (fun z => c*Real.sqrt (localEnergy ht (T z) x R)) ((8*R)^4*Y) := by
  let E := closedBall x (4*R)
  let ρ := (ν₂).restrict (E ×ˢ E)
  let F (z : Z × PT) := c * cropped ht (T z.1) R x z.2
  have hm : StronglyMeasurable F := by
    have hu : StronglyMeasurable (fun z : Z × PT => ((T z.1,x),z.2)) :=
      ((hT.comp_measurable measurable_fst).prodMk stronglyMeasurable_const).prodMk
        measurable_snd.stronglyMeasurable
    have hg : StronglyMeasurable (fun _ : Z × PT => c) := stronglyMeasurable_const
    have hu' := hg.mul ((cropped_cont ht R).comp_stronglyMeasurable hu)
    simp only [Function.comp_def,Pi.mul_def] at hu'
    exact hu'
  have he : ∀ u, Bound μ (2*p) (fun z => F (z,u)) Y := by
    intro u
    have hh : Measurable (fun z : Z => (z,u)) := measurable_id.prodMk measurable_const
    refine (hb u).major (hm.comp_measurable hh).aestronglyMeasurable ?_
    filter_upwards with z
    unfold F
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (cropped_le ht _ _ _ _) (norm_nonneg c)
  have hh : ∀ z, Real.sqrt (∫ u, ‖F (z,u)‖^2 ∂ρ) = c*Real.sqrt (localEnergy ht (T z) x R) := by
    intro z
    have hu : ∀ u ∉ E ×ˢ E, ‖F (z,u)‖^2 = 0 := by
      intro u hu
      have ho : ∀ y ∉ E, LocalAverage.cutoff x (2*R) y = 0 := by
        intro y h
        have h' := lt_of_not_ge (show ¬dist y x ≤ 4*R from h)
        exact LocalAverage.cutoff_off x (by positivity) y (by linarith)
      by_cases h : u.1 ∈ E
      · have h' : u.2 ∉ E := fun hk => hu ⟨h,hk⟩
        simp [F,cropped,ho _ h']
      simp [F,cropped,ho _ h]
    unfold ρ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hu,cropped_formula]
    simp only [F,norm_mul,Real.norm_of_nonneg hc,mul_pow,integral_const_mul,
      Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
  have h₁ := Bound.rms (ρ:=ρ) hp hy hm.aestronglyMeasurable he
  simp only [hh] at h₁
  refine h₁.mono (mul_le_mul_of_nonneg_right ?_ hy)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  unfold ρ
  rw [Measure.real,Measure.restrict_apply_univ,Measure.prod_prod, ENNReal.toReal_mul]
  have hv : (volume : Measure UnitTorus).real E ≤ (2*(4*R))^4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le x (by positivity))
  exact (mul_le_mul hv hv ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary

