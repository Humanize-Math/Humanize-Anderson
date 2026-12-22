import Critical.BornClamp
import Critical.BornEnergy

/-! Uniform moment control of the density throughout the initial range. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornClampPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
attribute [local instance] Critical.fourier_separable
namespace Density

private theorem scale_clip {B D g u t : ℝ} (hb : 0 < B) (hu : 0 < u) (ht : u^2 ≤ t) :
    (t*g^6/(B/u^2)^5)^4 * (Real.sqrt 24 * (D/u^2))^24 ≤
      (clipPrice B D * (g^2*t^2/u^4)^6)^2 := by
  let r := t/u^2
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr ht
  have h₀ : 0 ≤ r := zero_le_one.trans hr
  have hp := pow_le_pow_right₀ hr (show (4:ℕ) ≤ 24 by decide)
  calc
    _ = (clipPrice B D*g^12)^2*r^4 := by
      unfold r clipPrice
      field_simp
      ring
    _ ≤ (clipPrice B D*g^12)^2*r^24 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by unfold r; ring

private theorem meas_at (D : UnitTorus → Ω → ℝ) (hm : Measurable (Function.uncurry D)) (x) :
    Measurable (D x) := hm.comp (measurable_const.prodMk measurable_id)

theorem clip_small {B D : ℝ} (hb : 0 < B) (ht : i.ε^2 ≤ τ)
    (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) :
    Small P (clipWeight φ W i B τ)
      (clipPrice B D * (amplitudeSq i τ (coupling i.strength i.ε))^6) := by
  have hp := i.positive
  have ht' := (sq_pos_of_pos hp).trans_le ht
  let c := (τ*(coupling i.strength i.ε)^6/(B/i.ε^2)^5)^4
  have hc : 0 ≤ c := by unfold c; positivity
  let F (x) := initialNoiseTest φ i.positive x
  have hi (x) : Integrable (fun z => c * |W.evaluate (F x) z|^24) μ :=
    (whiteNoise_terminal_abs_moment_integrable W (F x) 24).const_mul _
  have hm := clip_meas φ W i B τ
  have hu (x) : Integrable (fun z => clipWeight φ W i B τ x z ^ 2) μ := by
    have he : Measurable (clipWeight φ W i B τ x) :=
      meas_at _ hm x
    refine (hi x).mono' (he.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [clip_major φ W i hb ht' x] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨by unfold clipPrice; positivity,hm,fun _ _ => sq_nonneg _,hu,?_⟩
  intro x
  refine (integral_mono_ae (hu x) (hi x) (clip_major φ W i hb ht' x)).trans ?_
  rw [integral_const_mul]
  have hw : (∫ z, |W.evaluate (F x) z|^24 ∂μ) ≤ (Real.sqrt 24 * ‖F x‖)^24 := by
    simpa only [show (2:ℕ)*12 = 24 by decide,show (2:ℝ)*(↑(12:ℕ)) = 24 by norm_num] using
      whiteNoise_terminal_even_abs_moment_le W (F x) 12
  exact (mul_le_mul_of_nonneg_left (hw.trans
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hd x) (Real.sqrt_nonneg _)) 24)) hc).trans
    (scale_clip hb hp ht)

end Density
end Critical.Trajectory.FirstContact.Outer
