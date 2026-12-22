import Critical.MeterRange

/-! Fubini for the scaled two-point derivative, under pointwise
second moments on the original samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

def power (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :=
  a.S^6 * ‖physicalHeatSmoothedKernel (warm_pos a.positive) T x‖^2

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

theorem point_energy {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → UnitTorusOperator}
    (hs : AEStronglyMeasurable T μ) {D : ℝ}
    (he : ∀ᵐ x ∂ν₂, Integrable (fun z => power a (T z) x) μ ∧
      (∫ z, power a (T z) x ∂μ) ≤ D^2) :
    Integrable (fun z => a.S^6 * energy (warm_pos a.positive) (T z)) μ ∧
      (∫ z, a.S^6 * energy (warm_pos a.positive) (T z) ∂μ) ≤ D^2 := by
  let F (x : (UnitTorus × UnitTorus) × Z) := power a (T x.2) x.1
  have hm := power_meas a hs
  have ho : Integrable F ((ν₂).prod μ) := by
    refine (integrable_prod_iff hm).mpr ⟨he.mono fun _ h => h.1,?_⟩
    refine (integrable_const (D^2)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    refine le_trans (le_of_eq ?_) hx.2
    exact integral_congr_ae (.of_forall fun z => Real.norm_of_nonneg
      (show 0 ≤ power a (T z) x from mul_nonneg (by positivity) (sq_nonneg _)))
  have hh (z : Z) : a.S^6 * energy (warm_pos a.positive) (T z) =
      ∫ x, F (x,z) ∂ν₂ := by
    rw [energy,← integral_const_mul]
    rfl
  simp_rw [hh]
  refine ⟨ho.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ ho,integral_prod _ ho]
  exact (integral_mono_ae ho.integral_prod_left (integrable_const (D^2))
    (he.mono fun _ h => h.2)).trans_eq (by simp)

end Shot
end Gauge
end Critical.Shield.Method.Vary
