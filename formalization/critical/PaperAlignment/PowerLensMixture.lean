import PaperAlignment.PowerLensKernel
import Critical.AnnulusFreeIntegrate
import Critical.AnnulusEvenBound
noncomputable section
namespace Critical.Tangent.FreeSum.Probe
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensMixtureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric
open Even
local notation "PT" => UnitTorus × UnitTorus


variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} [SFinite μ] {ν : Measure Γ} [IsProbabilityMeasure ν]
  {B C : ℝ} {F : Γ → Ω → ℂ}

theorem mix (hm : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ)) (hb : 0 ≤ B)
    (hy : ∀ᵐ q ∂ν, Bound μ 128 (F q) B) :
    Bound μ 128 (fun z => ∫ q, F q z ∂ν) B := by
  refine ⟨hb,hm.prod_swap.integral_prod_right',?_⟩
  rw [Nat.cast_ofNat]
  refine average_price (F:=F) hm.norm.aemeasurable (.of_forall fun _ => rfl) ?_
  filter_upwards [hy] with t ht
  simpa only [Nat.cast_ofNat] using ht.upper

theorem mix_set (hm : ∀ ρ : Measure Γ, [IsProbabilityMeasure ρ] →
      AEStronglyMeasurable (Function.uncurry F) (ρ.prod μ))
    (hb : 0 ≤ B) {U : Set Γ} (hU : MeasurableSet U)
    (hy : ∀ q ∈ U, Bound μ 128 (F q) B) :
    Bound μ 128 (fun z => ∫ q in U, F q z ∂ν) (ν.real U * B) := by
  by_cases h : ν U = 0
  · have hh : ν.restrict U = 0 := Measure.restrict_eq_zero.mpr h
    simp only [Measure.real,h,ENNReal.toReal_zero,zero_mul,hh,integral_zero_measure]
    exact ⟨le_rfl,aestronglyMeasurable_const,by simp⟩
  let ρ := (ν U)⁻¹ • ν.restrict U
  have ht := measure_ne_top ν U
  letI : IsProbabilityMeasure ρ :=
    ⟨by unfold ρ; rw [Measure.smul_apply,Measure.restrict_apply_univ,
      smul_eq_mul,ENNReal.inv_mul_cancel h ht]⟩
  have hy' : ∀ᵐ q ∂ρ, Bound μ 128 (F q) B := by
    unfold ρ
    refine (Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr ht)).mpr ?_
    filter_upwards [ae_restrict_mem hU] with q hq
    exact hy q hq
  have hscale := (mix (hm ρ) hb hy').scale (ν.real U)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at hscale
  have hh : (fun z => ν.real U • ∫ q, F q z ∂ρ) = fun z => ∫ q in U, F q z ∂ν := by
    funext z
    unfold ρ
    rw [integral_smul_measure,Measure.real,ENNReal.toReal_inv,
      smul_inv_smul₀ (ENNReal.toReal_ne_zero.mpr ⟨h,ht⟩)]
  rwa [hh] at hscale

theorem mix_split (hm : ∀ ρ : Measure Γ, [IsProbabilityMeasure ρ] →
      AEStronglyMeasurable (Function.uncurry F) (ρ.prod μ))
    (hi : ∀ z, Integrable (fun q => F q z) ν)
    (hb : 0 ≤ B) (hc : 0 ≤ C) {U : Set Γ} (hU : MeasurableSet U)
    (hy : ∀ q ∈ U, Bound μ 128 (F q) B)
    (hx : ∀ q, Bound μ 128 (F q) C) :
    Bound μ 128 (fun z => ∫ q, F q z ∂ν) (B + ν.real Uᶜ * C) := by
  have h := (mix_set (ν:=ν) hm hb hU hy).add
    (mix_set (ν:=ν) hm hc hU.compl fun q _ => hx q) (by decide)
  have he : ν.real U ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one
  have hEq (z) := integral_add_compl hU (hi z)
  simp_rw [hEq] at h
  exact h.mono (add_le_add (mul_le_of_le_one_left hb he) le_rfl)

end Critical.Tangent.FreeSum.Probe
end
