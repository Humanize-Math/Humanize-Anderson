import Critical.MaskDensity

/-! The continuous amplitude is a function of a merely measurable
spatial decision. Compact support gives a pointwise test for a cell to
be active, including at the boundary of the clipping interval. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 480000

variable {Z : Type} [MeasurableSpace Z]

theorem measurable_field (f : Z → C(UnitTorus, ℝ))
    (hf : ∀ x, Measurable (fun z => f z x)) : Measurable f := by
  let c : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  let r : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩
  have hc := continuousSample_stronglyMeasurable (fun z => c.comp (f z))
    (fun x => Complex.continuous_ofReal.measurable.comp (hf x))
  exact (ContinuousMap.continuous_postcomp (X := UnitTorus) r).measurable.comp hc.measurable

structure Choice (Z : Type) [MeasurableSpace Z] where
  F : Z → UnitTorus → ℝ
  measurable : Measurable (Function.uncurry F)
  range : ∀ ω y, F ω y ∈ Set.Icc (0:ℝ) 1

namespace Choice
variable (b : Choice Z) (d : Density) {w : ℝ} (hw : 0 < w)
  (η : Z → C(UnitTorus, ℝ))

def smooth (ω : Z) (x : UnitTorus) :=
  ∫ y, d.ρ hw (x,y) * b.F ω y ∂(volume : Measure UnitTorus)

theorem smooth_continuous (ω : Z) : Continuous (b.smooth d hw ω) := by
  have hf : Measurable (b.F ω) := b.measurable.comp measurable_prodMk_left
  apply continuous_of_dominated (bound := fun _ => ‖d.kernel hw‖)
  · intro x
    exact (((d.continuous hw).measurable.comp measurable_prodMk_left).mul hf).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun y => ?_
    have h := b.range ω y
    rw [norm_mul,Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) h.2).trans
      ((d.kernel hw).norm_coe_le_norm (x-y))
  · exact integrable_const _
  · exact ae_of_all _ fun y =>
      ((d.continuous hw).comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem smooth_measurable (x : UnitTorus) : Measurable (fun ω => b.smooth d hw ω x) := by
  have hm : Measurable (fun z : Z × UnitTorus => d.ρ hw (x,z.2) * b.F z.1 z.2) :=
    ((d.continuous hw).measurable.comp (measurable_const.prodMk measurable_snd)).mul b.measurable
  exact hm.stronglyMeasurable.integral_prod_right' |>.measurable

def mask (ω : Z) : C(UnitTorus, ℝ) :=
  ⟨fun x => ψ (b.smooth d hw ω x + j₀ (η ω x)),ψ_smooth.continuous.comp
    ((b.smooth_continuous d hw ω).add (j₀_smooth.continuous.comp (η ω).continuous))⟩

theorem mask_range (ω : Z) (x : UnitTorus) : b.mask d hw η ω x ∈ Set.Icc (0:ℝ) 1 :=
  ψ_range _

theorem mask_measurable (hη : Measurable η) : Measurable (b.mask d hw η) := by
  apply measurable_field
  intro x
  have he : Measurable (fun ω => η ω x) := (continuous_eval_const x).measurable.comp hη
  exact ψ_smooth.continuous.measurable.comp
    ((b.smooth_measurable d hw x).add (j₀_smooth.continuous.measurable.comp he))

def trigger (ω : Z) : Screen.Activation (b.mask d hw η ω) where
  ρ := d.ρ hw
  F := b.F ω
  ψ := ψ
  j₀ := fun x => j₀ (η ω x)
  convolution _ := rfl
  unit := d.unit hw
  floor x := by rw [neg_div]; exact (abs_le.mp (j₀_bound (η ω x))).1
  plateau _ h := ψ_on h.le

theorem active (ω : Z) (x : UnitTorus) (h : b.mask d hw η ω x ≠ 0) :
    ∃ y, dist x y ≤ w ∧ b.F ω y ≠ 0 := by
  by_contra! he
  have hz : b.smooth d hw ω x = 0 := by
    have hu (y : UnitTorus) : d.ρ hw (x,y) * b.F ω y = 0 := by
      rcases le_or_gt (dist x y) w with hp | hp
      · rw [he y hp,mul_zero]
      · rw [d.support hw x y hp,zero_mul]
    simp only [smooth,hu,integral_zero]
  apply h
  change ψ (b.smooth d hw ω x + j₀ (η ω x)) = 0
  exact ψ_off (by linarith only [hz,(abs_le.mp (j₀_bound (η ω x))).2])

end Choice
end Critical.Shield
