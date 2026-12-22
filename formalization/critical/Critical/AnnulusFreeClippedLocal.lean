import Critical.AnnulusFreePointConditional
import Critical.AnnulusFreeClipPrice

/-! Only the second moment of the difference between the two conditional
averages is needed. The discrepancy on a clipped sample is supported on
the exceptional set and handled with the original 128th moment. -/
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 420000
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℕ} {X Y G : α → ℝ}
    {a b d c : ℝ}

theorem projected_clipping [StandardBorelSpace α] (hm : m ≤ m₀) (hp : p ≠ 0)
    (hy : Y =ᵐ[μ] fun z => μ[G|m] z - ∫ u, G u ∂μ)
    (hx : Integrable X μ) (hz : (∫ z, X z ∂μ) = 0) (hg : Integrable G μ)
    (hb : Bound μ p (fun z => X z-d-c*G z) b) :
    Bound μ p (fun z => μ[X|m] z - c*Y z) (b+b) := by
  let V := fun z => X z-d-c*G z
  have hxd : Integrable (fun z => X z-d) μ := hx.sub (integrable_const d)
  have he : ‖d+c * ∫ z, G z ∂μ‖ ≤ b := by
    have hu := hb.mean hp
    rw [integral_sub hxd (hg.const_mul c),
      integral_sub hx (integrable_const d),integral_const_mul,
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,hz,
      zero_sub,show -d - c * (∫ z, G z ∂μ) = -(d + c * (∫ z, G z ∂μ)) by ring,norm_neg] at hu
    exact hu
  have h := (saved hb hp hm).add (.constant he) hp
  have ht : (fun z => μ[V|m] z + (d + c * ∫ u, G u ∂μ)) =ᵐ[μ]
      fun z => μ[X|m] z - c*Y z := by
    filter_upwards [hy,condExp_sub hxd (hg.const_mul c) m,
      condExp_sub hx (integrable_const d) m,condExp_smul c G m (μ:=μ)]
      with z h₁ h₂ h₃ h₄
    change μ[V|m] z = μ[fun u => X u - d|m] z - μ[fun u => c*G u|m] z at h₂
    change μ[fun u => X u - d|m] z = μ[X|m] z - μ[fun _ => d|m] z at h₃
    change μ[fun u => c*G u|m] z = c * μ[G|m] z at h₄
    rw [h₂,h₃,h₄,condExp_const hm,h₁]
    ring
  exact ⟨h.pos,h.measured.congr ht,(eLpNorm_congr_ae ht).symm.le.trans h.upper⟩

end Critical.Tangent.Even.Pieces.Twin

namespace Critical.Shield.Method.Vary.Gauge.Shot
open MeasureTheory Set Critical.Tangent.Even
set_option maxHeartbeats 360000
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X G : α → ℝ} {a c r D T B τ : ℝ} {S U : Set α}

theorem clipped_second [IsProbabilityMeasure μ] (hx : Bound μ 256 X D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-T) ≤ r)
    (hG : Measurable G) (hg : G =ᵐ[μ] S.indicator (fun z => trim a (X z/c)))
    (hc : 0 < c) (hu : Bound (μ.restrict S) 128 X B)
    (hU : MeasurableSet U) (hτ : μ.real U ≤ τ)
    (hw : ∀ z ∈ S, Real.exp (10*a)*c < |X z| → z ∈ U) :
    Bound μ 2 (fun z => X z-c*G z) (B*τ^(1/(2:ℝ)-1/128)+r) := by
  have h₁ := (((hu.indicator hs).shorten (by decide : 2 ≤ 128) (by decide) U).mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hτ
      (by norm_num : (0:ℝ) ≤ 1/(2:ℕ) - 1/(128:ℕ))) hu.pos)).indicator hU
  have h₂ := (((hx.short _ hp).mono hcost).indicator hs.compl).limit (by decide : 2 ≤ 128)
  refine (h₁.norm.add h₂.norm (by decide)).major
    (hx.measured.sub (measurable_const.mul hG).aestronglyMeasurable) ?_
  filter_upwards [hg] with z hz
  rw [hz,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hm : z ∈ S
  · rw [indicator_of_mem hm,indicator_of_not_mem (show z ∉ Sᶜ from fun h => h hm),
      norm_zero,add_zero,Real.norm_eq_abs,trim_exact _ _ hc]
    by_cases h : z ∈ U
    · rw [indicator_of_mem h,indicator_of_mem hm,Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (sub_le_self _ (by positivity))
    rw [indicator_of_not_mem h,norm_zero]
    exact max_le le_rfl (sub_nonpos.mpr (le_of_not_gt fun h' => h (hw z hm h')))
  rw [indicator_of_not_mem hm,indicator_of_mem (show z ∈ Sᶜ from hm),mul_zero,sub_zero]
  exact le_add_of_nonneg_left (norm_nonneg _)

end Critical.Shield.Method.Vary.Gauge.Shot
