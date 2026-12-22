import Critical.AnnulusFreeSlices

/-! A localized density need not integrate to the exact localized
measurement. Correct its constant term on the patch, charging the
cell error once and the pointwise error twice. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlAdjustRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlAdjustRowVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {N θ ℓ ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)
local notation "K" => UnitTorusOperator
variable {v : View n N θ} {F : Ω → K}
  {Y : S → Cell n → Ω → ℝ} {Z : Cell n → Ω → ℝ}

def meanPatch (ℓ : ℝ) (Y : S → Cell n → Ω → ℝ) (i : Cell n) (z : Ω) :=
  ((π₀).real (patch (1/(n:ℝ)) ℓ 0))⁻¹ * ∫ t in patch (1/(n:ℝ)) ℓ 0, Y t i z ∂π₀

def balance (ℓ : ℝ) (Y : S → Cell n → Ω → ℝ) (Z : Cell n → Ω → ℝ)
    (t : S) (i : Cell n) (z : Ω) :=
  2 * (Y t i z - meanPatch ℓ Y i z + Z i z)

structure ApproxSlices (μ : Measure Ω) (v : View n N θ) (x : UnitTorus) (ℓ ε : ℝ)
    (F : Ω → K) (Y : S → Cell n → Ω → ℝ) (Z : Cell n → Ω → ℝ) : Prop where
  measured : ∀ i, Measurable (fun p : (S) × Ω => v.localValue x (F p.2) i p.1)
  joint : ∀ i, Measurable (fun p : (S) × Ω => Y p.1 i p.2)
  integrable : ∀ i z, IntegrableOn (fun t => Y t i z) (patch (1/(n:ℝ)) ℓ 0) (π₀)
  cell : ∀ i, Bill μ (fun z => v.cellMean ℓ x (F z) i - Z i z) (ε/8)
  point : ∀ t ∈ patch (1/(n:ℝ)) ℓ 0, ∀ i, Bill μ (fun z =>
    (π₀).real (patch (1/(n:ℝ)) ℓ 0) * v.localValue x (F z) i t - Y t i z) (ε/8)

namespace ApproxSlices

theorem residual [SFinite μ] (a : ApproxSlices μ v x ℓ ε F Y Z)
    (hp : 0 < (λ₀)) (i : Cell n) :
    Bill μ (fun z => v.cellMean ℓ x (F z) i - meanPatch ℓ Y i z) (ε/8) := by
  let V (t : S) (z : Ω) := v.localValue x (F z) i t - (λ₀)⁻¹ * Y t i z
  have he : (fun z => v.cellMean ℓ x (F z) i - meanPatch ℓ Y i z) =
      fun z => ∫ t in U, V t z ∂π₀ := by
    funext z
    unfold V
    have hu := ((v.localValue_cont x (F z) i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn (s:=U) (μ:=π₀)
    rw [integral_sub hu ((a.integrable i z).const_mul _),integral_const_mul]
    rfl
  rw [he]
  refine average_scaled (Y:=V) (patch_meas _ _ _)
    ((a.measured i).sub (measurable_const.mul (a.joint i))) ?_ ?_
  · exact (a.cell i).nn
  intro t ht
  simp only [V,mul_sub,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  exact a.point t ht i

theorem install [SFinite μ] (a : ApproxSlices μ v x ℓ ε F Y Z)
    (hp : 0 < (λ₀)) (hz : ∀ i, Measurable (Z i)) :
    Slices μ v x ℓ ε F (fun t i z => (λ₀)⁻¹ * ((1/2) * balance ℓ Y Z t i z)) Z := by
  have hi i : Measurable (meanPatch ℓ Y i) :=
    measurable_const.mul (a.joint i).stronglyMeasurable.integral_prod_left.measurable
  refine ⟨a.measured,?_,?_,?_,?_⟩
  · intro i
    exact measurable_const.mul (measurable_const.mul (measurable_const.mul
      (((a.joint i).sub ((hi i).comp measurable_snd)).add ((hz i).comp measurable_snd))))
  · intro i z
    exact ((((a.integrable i z).sub (integrable_const _)).add (integrable_const _)).const_mul _
      |>.const_mul _).const_mul _
  · intro i z
    have hu : IntegrableOn (fun _ => meanPatch ℓ Y i z) (U) (π₀) := integrable_const _
    have hv : IntegrableOn (fun _ => Z i z) (U) (π₀) := integrable_const _
    have hw : IntegrableOn (fun t => Y t i z - meanPatch ℓ Y i z) (U) (π₀) :=
      (a.integrable i z).sub hu
    unfold balance
    rw [integral_const_mul,integral_const_mul,integral_const_mul,integral_add hw hv,
      integral_sub (a.integrable i z) hu,setIntegral_const,setIntegral_const,smul_eq_mul,
      smul_eq_mul,meanPatch,← mul_assoc (λ₀),mul_inv_cancel₀ hp.ne',one_mul,sub_self,zero_add,
      ← mul_assoc (1/2),one_div (2:ℝ),inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul,
      ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  · intro t ht i
    have hh := ((a.point t ht i).sub (a.residual hp i)).add (a.cell i)
    have he : (fun z => (λ₀) * (v.localValue x (F z) i t -
        (λ₀)⁻¹ * ((1/2) * balance ℓ Y Z t i z))) =
        fun z => ((λ₀) * v.localValue x (F z) i t - Y t i z -
          (v.cellMean ℓ x (F z) i - meanPatch ℓ Y i z)) +
          (v.cellMean ℓ x (F z) i - Z i z) := by
      funext z
      rw [mul_sub,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
      unfold balance
      ring
    rw [he]
    exact hh.mono (by linarith only [(a.cell i).nn])

end ApproxSlices
end Critical.Tangent.FreeSum
