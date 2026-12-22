import Critical.AnnulusFreeSlabs
import Critical.AnnulusFreeSlices
import Critical.AnnulusFreeDensity
import FixedMass.PhysicalEffectiveKernelReal

/-! Off-diagonal errors follow by integrating the pointwise heat-kernel moment.
The two deterministic marginal costs are paid only once. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlOffDiagonalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlOffDiagonalVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {N θ ℓ ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)
local notation "K" => UnitTorusOperator

private theorem slice_shift {Ω : Type*} [MeasurableSpace Ω] (J : (S) × Ω → ℝ)
    (q : S) (c : ℝ) (hj : Measurable J) : Measurable (fun p : (S) × Ω => c * J (p.1-q,p.2)) := by
  have hh : Measurable (fun p : (S) => p-q) := by
    exact (measurable_fst.sub_const q.1).prodMk (measurable_snd.sub_const q.2)
  have hw : Measurable (fun p : (S) × Ω => (p.1-q,p.2)) :=
    (hh.comp measurable_fst).prodMk measurable_snd
  exact (measurable_const (a:=c)).mul (hj.comp hw)

private theorem bill_slice {G : (S) × Ω → ℝ} (t : S) {c : ℝ}
    (hm : Measurable G) (hp : 0 ≤ c)
    (he : eLpNorm (fun z => G (t,z)) 128 μ ≤ ENNReal.ofReal c) :
    Bill μ (fun z => G (t,z)) c := by
  have ht : Measurable (fun z : Ω => (t,z)) := (measurable_const (a:=t)).prodMk measurable_id
  exact ⟨hp,hm.comp ht,he⟩

variable [NeZero n] {v : View n N θ} {F : Ω → K}
  {Y : S → Cell n → Ω → ℝ} {Z : Cell n → Ω → ℝ}

theorem Slices.kernel_meas (a : Slices μ v x ℓ ε F Y Z) :
    Measurable (fun p : (S) × Ω => (v.kernel (F p.2) p.1).re) := by
  let i : Cell n := 0
  let q := (tile x i,tile x i)
  have he : (fun p : (S) × Ω => (v.kernel (F p.2) p.1).re) =
      fun p => (1/(n:ℝ))^2*v.localValue x (F p.2) i (p.1-q) := by
    funext p
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    simp only [View.localValue,View.baseAt,q,sub_add_cancel,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (1/(n:ℝ))^2 ≠ 0),one_mul]
  rw [he]
  exact slice_shift _ q _ (a.measured i)

namespace View

local notation "V" => (core (1/(n:ℝ)) ℓ)ᶜ

def Exterior (v : View n N θ) (μ : Measure Ω) (F : Ω → K) (ℓ ε : ℝ) : Prop :=
  ∃ (ρ : S → ℝ) (D B : ℝ),
    Continuous ρ ∧ (∀ t, 0 < ρ t) ∧ 0 ≤ D ∧ 0 ≤ B ∧
    (∀ x : UnitTorus, (∫ y : UnitTorus, ρ (x,y)) ≤ D) ∧
    (∀ x : UnitTorus, (∫ y : UnitTorus, ρ (y,x)) ≤ D) ∧
    (∀ t ∈ (core (1/(n:ℝ)) ℓ)ᶜ,
      eLpNorm (fun z => (v.kernel (F z) t).re) 128 μ ≤ ENNReal.ofReal (B*ρ t)) ∧
    2*D*columnMass*v.w^2*B ≤ ε

omit [NeZero n] in
theorem Exterior.bill [SFinite μ] (h : v.Exterior μ F ℓ ε)
    (hy : Measurable (fun p : (S) × Ω => (v.kernel (F p.2) p.1).re))
    (hf : ∀ᵐ z ∂μ, ∀ f, unitTorusL2Conjugation (F z f) = F z (unitTorusL2Conjugation f)) (y : S) :
    Envelope μ (fun z => ‖v.distant ℓ y (F z)‖) ε := by
  obtain ⟨ρ,D,B,hc,hρ,hd,hb,hl,hr,hk,he⟩ := h
  let W := fun t => ‖v.window y t‖*ρ t
  let T := fun (t:S) (z:Ω) => ((v.w^2)⁻¹*(ρ t)⁻¹)*|(v.kernel (F z) t).re|
  have hw : Continuous W := (v.window_cont y).norm.mul hc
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
    refine (mul_le_mul_of_nonneg_right (v.under_window y hc (fun t => (hρ t).le) hd hl hr)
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
  rw [show ‖v.window y t‖ * ρ t * ((v.w ^ 2)⁻¹ * (ρ t)⁻¹ * |(v.kernel (F z) t).re|) =
      ‖v.window y t‖ * (v.w ^ 2)⁻¹ * |(v.kernel (F z) t).re| * (ρ t * (ρ t)⁻¹) by ring,
    mul_inv_cancel₀ hp.ne',mul_one]
  ring

end View
end Critical.Tangent.FreeSum
