import Critical.TransitHeatPair
import Critical.TransitPointMix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Backheat
open Finset

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)

local instance heatEnergyVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

private theorem power_meas {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Z => power a (T x.2) x.1)
      ((ν₂).prod μ) := by
  let H := physicalHeatVector (L := 1) (warm_pos a.positive)
  have hc : Continuous (fun x : (UnitTorus × UnitTorus) × UnitTorusOperator =>
      a.S^6*‖⟪H x.1.1,x.2 (H x.1.2)⟫_ℂ‖^2) := by
    have hh : Continuous H := continuous_physicalHeatVector _
    exact continuous_const.mul ((((hh.comp continuous_fst.fst).inner
      (continuous_snd.clm_apply (hh.comp continuous_fst.snd))).norm).pow _)
  have hu : AEStronglyMeasurable (fun x : (UnitTorus × UnitTorus) × Z => x.1) ((ν₂).prod μ) :=
    measurable_fst.aestronglyMeasurable
  have hv : AEStronglyMeasurable (T ∘ Prod.snd) ((ν₂).prod μ) :=
    hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hp := hc.comp_aestronglyMeasurable (hu.prodMk hv)
  exact hp


def bump (c : UnitTorus) (R : ℝ) (p : UnitTorus × UnitTorus) :=
  (LocalAverage.cutoff c (2*R) p.1)^2 * (LocalAverage.cutoff c (2*R) p.2)^2

theorem bump_range (c : UnitTorus) (R : ℝ) (p : UnitTorus × UnitTorus) :
    bump c R p ∈ Set.Icc (0:ℝ) 1 := by
  have hc := LocalAverage.cutoff_range c (2*R)
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), mul_le_one₀
    (pow_le_one₀ (hc _).1 (hc _).2) (sq_nonneg _) (pow_le_one₀ (hc _).1 (hc _).2)⟩

theorem bump_cont (c : UnitTorus) (R : ℝ) : Continuous (bump c R) :=
  (((LocalAverage.cutoff c (2*R)).continuous.comp continuous_fst).pow 2).mul
    (((LocalAverage.cutoff c (2*R)).continuous.comp continuous_snd).pow 2)

theorem volume_bound (c : UnitTorus) {R : ℝ} (hR : 0 < R) :
    (∫ p, bump c R p ∂ν₂) ≤ (8*R)^8 := by
  let E := Metric.closedBall c (4*R)
  have he : ∀ p ∉ E ×ˢ E, bump c R p = 0 := by
    intro p hp
    have hu : ∀ y ∉ E, LocalAverage.cutoff c (2*R) y = 0 := by
      intro y hy
      have hh := lt_of_not_ge (show ¬dist y c ≤ 4*R from hy)
      exact LocalAverage.cutoff_off c (by positivity) y (by linarith)
    by_cases h : p.1 ∈ E
    · have h' : p.2 ∉ E := fun hk => hp ⟨h,hk⟩
      simp [bump,hu _ h']
    · simp [bump,hu _ h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  have hi := (bump_cont c R).integrable_of_hasCompactSupport
    (μ := ν₂) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi.integrableOn (integrable_const (1:ℝ))
    (fun p => (bump_range c R p).2)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
  have hv : (volume : Measure UnitTorus).real E ≤ (2*(4*R))^4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le c (by positivity))
  exact (mul_le_mul hv hv ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)

/-- Taking a local square before averaging recovers the square of the four-dimensional
volume gain, without maximizing a random kernel over uncountably many centers. -/
theorem local_cost {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) {D : ℝ}
    (he : ∀ᵐ x ∂ν₂, Cost μ (fun z => power a (T z) x) D)
    (c : UnitTorus) {R : ℝ} (hR : 0 < R) :
    Cost μ (fun z => a.S^6 * localEnergy (warm_pos a.positive) (T z) c R) ((8*R)^4*D) := by
  let F (x : (UnitTorus × UnitTorus) × Z) := bump c R x.1 * power a (T x.2) x.1
  have hm : AEStronglyMeasurable F ((ν₂).prod μ) :=
    ((bump_cont c R).measurable.comp measurable_fst).aestronglyMeasurable.mul (power_meas a hs)
  have ho : Integrable F ((ν₂).prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨he.mono fun x h => h.1.const_mul (bump c R x),?_⟩
    refine (integrable_const (D^2)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hF (z : Z) : ‖F (x,z)‖ = F (x,z) :=
      Real.norm_of_nonneg (mul_nonneg (bump_range _ _ _).1
        (mul_nonneg (by positivity) (sq_nonneg _)))
    change (∫ z, ‖F (x,z)‖ ∂μ) ≤ D^2
    simp_rw [hF]
    change (∫ z, bump c R x * power a (T z) x ∂μ) ≤ D^2
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hx.2 (bump_range _ _ _).1).trans
      (mul_le_of_le_one_left (sq_nonneg _) (bump_range _ _ _).2)
  have hh (z : Z) : a.S^6 * localEnergy (warm_pos a.positive) (T z) c R =
      ∫ x, F (x,z) ∂ν₂ := by
    rw [localEnergy,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    unfold F bump power
    dsimp only
    ring
  unfold Cost
  simp_rw [hh]
  refine ⟨ho.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ ho,integral_prod _ ho]
  have hi := (bump_cont c R).integrable_of_hasCompactSupport
    (μ := ν₂) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_ae ho.integral_prod_left (hi.mul_const (D^2)) ?_).trans ?_
  · filter_upwards [he] with x hx
    change (∫ z, bump c R x * power a (T z) x ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hx.2 (bump_range _ _ _).1
  rw [integral_mul_const,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (volume_bound c hR) (sq_nonneg _)

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
