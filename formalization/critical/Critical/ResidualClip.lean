import Critical.ResidualNoise
import Critical.BornClampOp

/-! A fourth density moment for the discrepancy between the
clipped and original noise, measured at the observation time. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseClipFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseClipTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Shield.Alarm ProbabilityTheory

def clipFee (B D : ℝ) := (Real.sqrt 48 * D)^12 / B^10

private theorem scale {B D g u t : ℝ} (hb : 0 < B) (hu : 0 < u) (ht : u^2 ≤ t) :
    ((t*g^6/(B/u^2)^5)^4)^2 * (Real.sqrt 48 * (D/u^2))^48 ≤
      ((clipFee B D * (g^2*t^2/u^4)^6)^2)^2 := by
  let r := t/u^2
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr ht
  have hp := pow_le_pow_right₀ hr (show (8:ℕ) ≤ 48 by decide)
  calc
    _ = (clipFee B D*g^12)^4*r^8 := by
      unfold r clipFee
      field_simp
      ring
    _ ≤ (clipFee B D*g^12)^4*r^48 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by unfold r;ring

private theorem clip_slice (D : UnitTorus → Ω → ℝ)
    (hm : Measurable (Function.uncurry D)) (x : UnitTorus) : Measurable (D x) :=
  hm.comp (measurable_const.prodMk measurable_id)

theorem clip_covered (hb : 0 < B) (ht : i.ε^2 ≤ t)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) :
    Covered P (Density.clipOperator φ W i B t)
      (clipFee B D * (amplitudeSq i t (coupling i.strength i.ε))^6) := by
  have hp := i.positive
  have ht' := (sq_pos_of_pos hp).trans_le ht
  let c := (t*(coupling i.strength i.ε)^6/(B/i.ε^2)^5)^4
  let F (x) := initialNoiseTest φ i.positive x
  have hi (x) : Integrable (fun z => c^2 * |W.evaluate (F x) z|^48) μ :=
    (whiteNoise_terminal_abs_moment_integrable W (F x) 48).const_mul _
  have hm := Density.clip_meas φ W i B t
  refine ⟨_,⟨by unfold clipFee; positivity,hm,fun _ _ => sq_nonneg _,?_⟩,
    Density.clip_bounds φ W i B t⟩
  intro x
  have he : Measurable (Density.clipWeight φ W i B t x) :=
    clip_slice _ hm x
  have hc : ∀ᵐ z ∂μ, (Density.clipWeight φ W i B t x z^2)^2 ≤ c^2*|W.evaluate (F x) z|^48 := by
    filter_upwards [Density.clip_major φ W i hb ht' x] with z hz
    exact (pow_le_pow_left₀ (sq_nonneg _) hz 2).trans_eq (by unfold c F;ring)
  have hu : Integrable (fun z => (Density.clipWeight φ W i B t x z ^ 2)^2) μ := by
    refine (hi x).mono' ((he.pow_const 2).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hc] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨sq_nonneg _,fun _ => sq_nonneg _,he.pow_const _,hu,
    (integral_mono_ae hu (hi x) hc).trans ?_⟩
  rw [integral_const_mul]
  have hw : (∫ z, |W.evaluate (F x) z|^48 ∂μ) ≤ (Real.sqrt 48 * ‖F x‖)^48 := by
    simpa only [show (2:ℕ)*24 = 48 by decide,show (2:ℝ)*(↑(24:ℕ)) = 48 by norm_num] using
      whiteNoise_terminal_even_abs_moment_le W (F x) 24
  exact (mul_le_mul_of_nonneg_left (hw.trans
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hd x) (Real.sqrt_nonneg _)) 48)) (sq_nonneg _)).trans
    (scale hb hp ht)

end Residual

end Critical.Trajectory.FirstContact.Outer
