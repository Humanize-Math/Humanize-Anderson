import PaperAlignment.PowerLensTouch
import Critical.AnnulusFreeExterior
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensFringeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric Seed Modes
local instance lensFringeVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

namespace Lens
variable {n : ℕ} {N θ : ℝ} {v : View n N θ} (ℒ : Lens v)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator


open View (columnMass)
open private bill_slice from Critical.AnnulusFreeExterior

variable {D : ℝ} {w : S → ℝ}

theorem under_window (y : S) (hc : Continuous w) (hn : ∀ t, 0 ≤ w t) (hd : 0 ≤ D)
    (hl : ∀ x : α, (∫ u : α, w (x,u)) ≤ D)
    (hr : ∀ x : α, (∫ u : α, w (u,x)) ≤ D) :
    (∫ t, ‖ℒ.window y t‖ * w t ∂π₀) ≤ 2*(D*(columnMass*v.w^4)) := by
  let f := ℒ.profile y.1
  let g := ℒ.profile y.2
  have hf : Continuous f := ℒ.profile_cont _
  have hg : Continuous g := ℒ.profile_cont _
  have hi {p : S → ℝ} (hh : Continuous p) : Integrable p (π₀) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc₁ : Integrable (fun t : S => w t * ‖f t.1‖^2) (π₀) := hi (hc.mul ((hf.comp continuous_fst).norm.pow 2))
  have hc₂ : Integrable (fun t : S => w t * ‖g t.2‖^2) (π₀) := hi (hc.mul ((hg.comp continuous_snd).norm.pow 2))
  have h₁ : (∫ t : S, w t * ‖f t.1‖^2 ∂π₀) ≤ D*(columnMass*v.w^4) := by
    rw [integral_prod _ hc₁]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ℒ.profile_square y.1) hd)
    rw [← integral_const_mul]
    refine integral_mono hc₁.integral_prod_left
      (((hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul D)
      (fun x => ?_)
    dsimp only
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hl x) (sq_nonneg _)
  have h₂ : (∫ t : S, w t * ‖g t.2‖^2 ∂π₀) ≤ D*(columnMass*v.w^4) := by
    rw [integral_prod_symm _ hc₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ℒ.profile_square y.2) hd)
    rw [← integral_const_mul]
    refine integral_mono hc₂.integral_prod_right
      (((hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul D)
      (fun x => ?_)
    dsimp only
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← integral_add hc₁ hc₂]
  refine integral_mono (hi ((ℒ.window_cont y).norm.mul hc)) (hc₁.add hc₂) fun t => ?_
  change ‖conj (f t.1)*g t.2‖ * w t ≤ w t * ‖f t.1‖^2 + w t * ‖g t.2‖^2
  rw [norm_mul,Complex.norm_conj,mul_comm _ (w t),← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith only [sq_nonneg (‖f t.1‖-‖g t.2‖),sq_nonneg ‖f t.1‖,sq_nonneg ‖g t.2‖])
    (hn t)


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → K} {ℓ ε : ℝ}
local notation "V" => (core (1/(n:ℝ)) ℓ)ᶜ

theorem remote_bill [SFinite μ] (h : v.Exterior μ F ℓ ε)
    (hy : Measurable (fun p : (S) × Ω => (v.kernel (F p.2) p.1).re))
    (hf : ∀ᵐ z ∂μ, ∀ f, unitTorusL2Conjugation (F z f) = F z (unitTorusL2Conjugation f)) (y : S) :
    Envelope μ (fun z => ‖ℒ.distant ℓ y (F z)‖) ε := by
  obtain ⟨ρ,D,B,hc,hρ,hd,hb,hl,hr,hk,he⟩ := h
  let W := fun t => ‖ℒ.window y t‖*ρ t
  let T := fun (t:S) (z:Ω) => ((v.w^2)⁻¹*(ρ t)⁻¹)*|(v.kernel (F z) t).re|
  have hw : Continuous W := (ℒ.window_cont y).norm.mul hc
  have hw₀ (t) : 0 ≤ W t := mul_nonneg (norm_nonneg _) (hρ _).le
  have ht : Measurable (Function.uncurry T) :=
    ((measurable_const (a:=(v.w^2)⁻¹)).mul (hc.measurable.comp measurable_fst).inv).mul hy.abs
  have htv (t:S) (hs : t ∈ (V)) : Bill μ (T t) ((v.w^2)⁻¹*B) := by
    have h' : Bill μ (fun z => (v.kernel (F z) t).re) (B * ρ t) :=
      bill_slice t hy (mul_nonneg hb (hρ t).le) (hk t hs)
    refine ((bill_absolute h').scale ((v.w^2)⁻¹*(ρ t)⁻¹)).mono ?_
    have hw' := v.positive
    have hp := hρ t
    rw [abs_of_pos (by positivity : 0 < (v.w^2)⁻¹*(ρ t)⁻¹)]
    exact le_of_eq (by field_simp; ring)
  have hi := density_bill (ν:=π₀) (μ:=μ) (Y:=T) (core_meas _ _).compl
    hw.measurable hw₀ (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ht (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hb) htv
  refine ⟨_,hi.mono ?_,?_⟩
  · have hw' := v.positive
    refine (mul_le_mul_of_nonneg_right (ℒ.under_window y hc (fun t => (hρ t).le) hd hl hr)
      (by positivity : 0 ≤ (v.w^2)⁻¹*B)).trans ?_
    exact le_trans (le_of_eq (by field_simp; ring)) he
  filter_upwards [hf] with z hz
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards with t
  have hh : ((v.kernel (F z) t).re:ℂ) = v.kernel (F z) t :=
    physicalHeatSmoothedKernel_real_of_conjugation _ (F z) hz t.1 t.2
  have hm : ‖v.kernel (F z) t‖ = |(v.kernel (F z) t).re| := by
    exact (congrArg norm hh.symm).trans
      ((Complex.norm_real _).trans (Real.norm_eq_abs _))
  simp only [intensity,W,T,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),hm]
  have hp := hρ t
  rw [show ‖ℒ.window y t‖ * ρ t * ((v.w ^ 2)⁻¹ * (ρ t)⁻¹ * |(v.kernel (F z) t).re|) =
      ‖ℒ.window y t‖ * (v.w ^ 2)⁻¹ * |(v.kernel (F z) t).re| * (ρ t * (ρ t)⁻¹) by ring,
    mul_inv_cancel₀ hp.ne',mul_one]
  ring


end Lens
end Critical.Tangent.FreeSum
end
