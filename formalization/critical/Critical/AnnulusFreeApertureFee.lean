import Critical.AnnulusFreeApertureLoss
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology Metric PAM4D FixedMass
open Cylindrical Cylindrical.Channel Cylindrical.Local
open scoped FixedMass InnerProductSpace Classical
local instance whirlApertureFeeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω}
    {x : UnitTorus} {R c M B : ℝ} {Y : Ω → Directions l}
    {F : Ω → (Directions l) →L[ℝ] ℝ}

theorem aperture_fee (hu : r.info (closedBall x R) ≤ m₀)
    (hi : Integrable F μ) (hM : ∀ᵐ z ∂μ, ‖F z‖ ≤ M) (hM' : 0 ≤ M)
    (hc : 0 < c) (hH : ∀ᵐ z ∂μ, z ∈ H)
    (hm : StronglyMeasurable[r.completed.info (closedBall x R)] Y)
    (hy : Even.Bound μ 128 Y B)
    (hs : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall x R))
    {S : Set Ω} (hS : MeasurableSet S)
    (hg : ∀ᵐ z ∂μ, z ∉ S → ‖F z‖ ≤ c/2) :
    |∫ z, apertureField μ r H x R c F z (Y z) - F z (Y z) ∂μ| ≤
      Real.sqrt (μ.real S * M / (c/2)) * (M*B) := by
  let A := blocked μ r x R c F
  have ha : μ.real A ≤ μ.real S * M / (c/2) := by
    refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [mul_comm (μ.real A)]
    refine (aperture_charge hu hi hS hg hc.le).trans ?_
    have he := integral_mono_ae (μ:=μ.restrict S) hi.norm.integrableOn
      (integrable_const M) (ae_restrict_of_ae hM)
    simpa only [setIntegral_const,smul_eq_mul] using he
  have hp : Even.Bound μ 128 (fun z => F z (Y z)) (M*B) := by
    have hh : Continuous (fun q : ((Directions l) →L[ℝ] ℝ) × (Directions l) => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    refine hy.weighted hM' (hh.comp_aestronglyMeasurable (hi.1.prodMk hy.measured)) ?_
    filter_upwards [hM] with z hz
    exact (F z).le_of_opNorm_le hz _
  rw [aperture_pair hu hi hM hc.le hH hm (hy.mem.integrable (by norm_num)) hs,
    abs_neg,←Real.norm_eq_abs]
  exact (hp.event_mean A).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) hp.pos)

end Critical.Tangent.FreeSum
