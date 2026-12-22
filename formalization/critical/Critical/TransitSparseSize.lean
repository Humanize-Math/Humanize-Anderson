import Critical.TransitSparsePair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseSizeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Backheat Room
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

variable {μ : Measure Y}

theorem sizeKernel_nn (R : UnitTorusOperator) : 0 ≤ sizeKernel a R :=
  integral_nonneg fun _ => norm_nonneg _

theorem sizeKernel_meas [IsFiniteMeasure μ] {T : Y → UnitTorusOperator}
    (ht : AEStronglyMeasurable T μ) : AEStronglyMeasurable (fun z => sizeKernel a (T z)) μ := by
  let H := physicalHeatVector (L := 1) (warm_pos a.positive)
  have hc : Continuous (fun x : UnitTorusOperator × (UnitTorus × UnitTorus) =>
      ‖⟪H x.2.1,x.1 (H x.2.2)⟫_ℂ‖) := by
    have hh : Continuous H := continuous_physicalHeatVector _
    exact ((hh.comp continuous_snd.fst).inner
      (continuous_fst.clm_apply (hh.comp continuous_snd.snd))).norm
  have hu : AEStronglyMeasurable (T ∘ Prod.fst) (μ.prod (ν₂)) :=
    ht.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hv : AEStronglyMeasurable (fun x : Y × (UnitTorus × UnitTorus) => x.2)
      (μ.prod (ν₂)) := measurable_snd.aestronglyMeasurable
  have hh := hc.comp_aestronglyMeasurable (hu.prodMk hv)
  exact hh.integral_prod_right'

theorem sizeKernel_cost (R : UnitTorusOperator) :
    Integrable (fun x => ‖physicalHeatSmoothedKernel (warm_pos a.positive) R x‖) (ν₂) :=
  (continuous_physicalHeatSmoothedKernel _ _).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sizeKernel_add (R T : UnitTorusOperator) :
    sizeKernel a (R+T) ≤ sizeKernel a R + sizeKernel a T := by
  unfold sizeKernel
  rw [← integral_add (sizeKernel_cost a R) (sizeKernel_cost a T)]
  refine integral_mono (sizeKernel_cost a _) ((sizeKernel_cost a R).add (sizeKernel_cost a T))
    (fun x => ?_)
  rw [physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right]
  exact norm_add_le _ _

theorem sizeKernel_sum {s : Finset ℕ} (T : ℕ → UnitTorusOperator) :
    sizeKernel a (∑ l ∈ s, T l) ≤ ∑ l ∈ s, sizeKernel a (T l) := by
  induction s using Finset.induction_on with
  | empty => simp [sizeKernel,physicalHeatSmoothedKernel]
  | insert l s hl ih =>
    rw [Finset.sum_insert hl,Finset.sum_insert hl]
    exact (sizeKernel_add a _ _).trans (add_le_add le_rfl ih)

namespace Sparse

variable {g : Y → ℝ} {D L : ℝ} {T : Y → UnitTorusOperator}

def Paid (μ : Measure Y) (F : Y → ℝ) (H : ℝ) :=
  ∀ (g : Y → ℝ), AEStronglyMeasurable g μ → (∀ z, 0 ≤ g z) →
    ∀ {L : ℝ}, 0 ≤ L → eLpNorm g 16 μ ≤ ENNReal.ofReal L →
      Integrable (fun z => g z * F z) μ ∧ (∫ z, g z * F z ∂μ) ≤ L*H

theorem Paid.sq [IsFiniteMeasure μ] {F : Y → ℝ} (hμ : μ.real univ ≤ 1) (hd : 0 ≤ D)
    (hf : AEStronglyMeasurable F μ) (hc : ∀ z, 0 ≤ F z)
    (hi : Cost μ (fun z => F z^2) D) : Paid μ F D := by
  intro g hg hg₀ L hl he
  exact District.paid hf hg hc hg₀ hl hd (District.weighted hμ le_rfl hg hl he)
    ⟨_,hi,.of_forall fun _ => le_rfl⟩

theorem combine [IsFiniteMeasure μ] {s : Finset ℕ} {F : Y → ℝ} {U : ℕ → Y → ℝ} {H M : ℝ}
    (ht : AEStronglyMeasurable T μ)
    (hu : ∀ᵐ z ∂μ, sizeKernel a (T z) ≤ F z + ∑ l ∈ s, U l z)
    (hf : Paid μ F D) (hw : ∀ l ∈ s, Paid μ (U l) H)
    (hp : D + s.card * H ≤ M) :
    Local a μ T M := by
  intro g hg hg₀ L hl he
  obtain ⟨hi,hj⟩ := hf g hg hg₀ hl he
  have hc := fun l h => hw l h g hg hg₀ hl he
  let G z := g z * F z + ∑ l ∈ s, g z * U l z
  have hd : Integrable G μ :=
    hi.add (integrable_finset_sum s fun l h => (hc l h).1)
  have hm : ∀ᵐ z ∂μ, ‖g z * sizeKernel a (T z)‖ ≤ G z := by
    filter_upwards [hu] with z hz
    unfold G
    rw [Real.norm_of_nonneg (mul_nonneg (hg₀ z) (sizeKernel_nn a _)),← Finset.mul_sum,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left hz (hg₀ z)
  have hI := hd.mono' (hg.mul (sizeKernel_meas a ht)) hm
  refine ⟨hI,(integral_mono_ae hI hd (hm.mono fun z hz => (le_abs_self _).trans hz)).trans ?_⟩
  unfold G
  rw [integral_add hi (integrable_finset_sum s fun l h => (hc l h).1),
    integral_finset_sum s (fun l h => (hc l h).1)]
  refine (add_le_add hj (Finset.sum_le_sum (fun l h => (hc l h).2))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hp hl)

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
