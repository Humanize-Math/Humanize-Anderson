import PaperAlignment.ShapeQuadratic
import PaperAlignment.ShapeReadBulk
import Critical.TangentThirdSizes

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance segR3QuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance segR3QuietTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

open Shield (testing)

theorem segment_local_noise (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff}, i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ).radius+3)) < 1 →
      ∀ {w g t R : ℝ}, 0 < w → 0 < g → 1 ≤ t → 0 ≤ R →
      Quiet P (source (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) W i (w^2) g) R (w^2*(g*(66*(C/i.ε^2)*t)))
        ((2*R/i.ε+2)^4*(1026*Real.exp (-(t^2)))) := by
  obtain ⟨K,hK,hlip⟩ := Shield.Alarm.OffBall.Source.Boot.segment_lip φ ψ
  let b := (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)
  let C := physicalNoiseScale b.radius b.bound K
  have hb := (abs_nonneg (b.φ 0)).trans (b.bounded 0)
  have hc : 0 < C := physicalNoiseScale_pos b.radius_nonneg hb hK
  refine ⟨C,hc,?_⟩
  intro tₛ htₛ i hi w g t R hw hg ht hR x
  let φ := (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ)
  have hi' := i.positive
  let ξ (x : UnitTorus) (z : Ω) := (φ.sample W i.ε z x).re
  let E := {z | ∃ v ∈ Metric.closedBall x R, 66*(C/i.ε^2)*t < |ξ v z|}
  have hh := microscopicNoise_local_sup_tail hi' φ.radius_nonneg hb hK hi
    (by positivity : 0 ≤ R) x W φ.smooth.continuous.measurable φ.support φ.bounded (hlip htₛ) ξ
    (fun z => Complex.continuous_re.comp (φ.sample W i.ε z).continuous)
    (fun x => by
      filter_upwards [φ.sample_ae W hi' x] with z hz
      simp [ξ,hz]) t ht
  refine ⟨toMeasurable μ E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  · intro z hz f hf
    have hz' : z ∉ E := fun h => hz (subset_toMeasurable μ E h)

    let d := w^2*(g*(66*(C/i.ε^2)*t))
    have hd : 0 ≤ d := by have := zero_le_one.trans ht;unfold d;positivity
    suffices he : ‖source φ W i (w^2) g z f‖ ≤ ‖(d:ℂ) • f‖ by
      rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg hd] at he
    apply Lp.norm_le_norm_of_ae_le
    simp only [source,freeNoise,ContinuousLinearMap.smul_apply]
    let F := torusMultiplication (φ.sample W i.ε z) f
    filter_upwards [hf,Lp.coeFn_smul ((w^2:ℝ):ℂ) ((g:ℂ) • F),
      Lp.coeFn_smul (g:ℂ) F,torusMultiplication_coe (φ.sample W i.ε z) f,
      Lp.coeFn_smul (d:ℂ) f] with v hv h₃ h₄ h₅ h₇
    change ‖(((w^2:ℝ):ℂ) • ((g:ℂ) • F) : H) v‖ ≤ _
    rw [h₃,Pi.smul_apply,h₄,Pi.smul_apply,show F v = _ from h₅,
      h₇,Pi.smul_apply,norm_smul (d:ℂ),Complex.norm_real,Real.norm_of_nonneg hd]
    by_cases hm : v ∈ testing R x
    · have h₆ : |ξ v z| ≤ 66*(C/i.ε^2)*t := le_of_not_gt fun h => hz' ⟨v,hm,h⟩
      have hv' : φ.sample W i.ε z v = (ξ v z:ℂ) :=
        Complex.ext rfl (φ.sample_real W i.ε z v)
      rw [norm_smul,norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
        Complex.norm_real,Real.norm_of_nonneg hg.le,hv',Complex.norm_real,Real.norm_eq_abs,
        ← mul_assoc g,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ hg.le) (sq_nonneg w))
        (norm_nonneg _)
    · simp [hv hm]

theorem segment_moderate (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff}, i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ).radius+3)) < 1 →
      ∀ {w g L : ℝ}, 0 < w → 0 < g → Scale t 3 (w^2/i.ε^2) →
      Scale t (-49) g → Scale t 101 L →
      Quiet P (source (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) W i (w^2) g) (L*w/4) (t^(-44:ℤ)) (t^(-(n:ℤ))) := by
  obtain ⟨C,hC,h⟩ := segment_local_noise φ ψ W
  filter_upwards [eventually_ge_atTop (66*C),quiet_power n] with t h₁ h₂
  intro tₛ htₛ i hi w g L hw hg hs hq hl x
  have he := i.positive
  have ht := hs.pos
  have hl' := hl.nn
  obtain ⟨E,hE,hp,hb⟩ := h htₛ hi hw hg hs.unit (by positivity : 0 ≤ L*w/4) x
  have h₃ : Scale t 2 (w/i.ε) := by
    have hh := hs.root (by decide : (3:ℤ) ≤ 2+2)
    rwa [← div_pow,Real.sqrt_sq (by positivity)] at hh
  have h₄ := (hl.mul h₃).times 2 (by norm_num) hs.big
  have h₅ := h₄.add (Scale.fixed hs.big (by norm_num : (0:ℝ) ≤ 2) hs.big)
    (by decide : (101:ℤ)+2+1 < 106) (by decide)
  have h₆ := (((hs.mul hq).mul (Scale.fixed hs.big ht.le le_rfl)).times (66*C)
    (by positivity) h₁).le
  refine ⟨E,hE,hp.trans (h₂ _ (h₅.shrink (by positivity) ?_)),?_⟩
  · rw [show 2*(L*w/4)/i.ε = L*(w/i.ε)/2 by ring]
    linarith only [show 0 ≤ L*(w/i.ε) by positivity]
  intro z hz f hf
  exact (hb z hz hf).trans (mul_le_mul_of_nonneg_right
    (le_trans (le_of_eq (by ring)) h₆) (norm_nonneg _))

namespace Touch
variable (η χ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem diagonal_envelope :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).radius+3)) < 1 → i.ε * (2*((Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ).radius+3)) < 1 →
      ∀ {t g : ℝ}, 0 < t → 0 < g → g*Real.sqrt i.length ≤ 16 → t/i.ε^2 ≤ A →
      ∃ Λ : Ω → ℝ, Bulk P Λ A ∧
        (∀ z, t*‖freeNoise (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i g z‖ ≤ Λ z) ∧ (∀ z, t*‖freeNoise (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i g z‖ ≤ Λ z) := by
  obtain ⟨B,hB,hb⟩ := segment_peak_moment η χ W (by decide : 0 < (12:ℕ))
  obtain ⟨C,hC,hc⟩ := segment_peak_moment η χ W (by decide : 0 < (12:ℕ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1+B+C)] with A ha ha'
  intro tₛ htₛ i hL he hi hj t g ht hg hu hs
  let X := peak (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i t g
  let Y := peak (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i t g
  have hx : Measurable X := peak_measurable (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i _ _
  have hy : Measurable Y := peak_measurable (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i _ _
  have h₀ (z) : 0 ≤ X z := peak_nn (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z
  have h₁ (z) : 0 ≤ Y z := peak_nn (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z
  let F : Ω → ℝ := fun _ => 1
  let Λ := F+X+Y
  have hh (z) : 1+X z+Y z = Λ z := rfl
  refine ⟨Λ,bulk_of ha ((measurable_const.add hx).add hy) (fun z => ?_) ?_,
    fun z => (peak_bound (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z).trans ?_,fun z => (peak_bound (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) W i ht hg z).trans ?_⟩
  · rw [← hh]
    linarith only [h₀ z,h₁ z]
  · have hi' := i.positive
    have hu' : eLpNorm F ((12:ℕ):ℝ≥0∞) μ = ENNReal.ofReal 1 := by
      unfold F
      rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp
    have hf : Measurable F := measurable_const
    refine (eLpNorm_add_le (hf.add hx).aestronglyMeasurable hy.aestronglyMeasurable
      (by norm_num)).trans ((add_le_add
        ((eLpNorm_add_le hf.aestronglyMeasurable hx.aestronglyMeasurable
          (by norm_num)).trans (add_le_add hu'.le (hb hL he hi ht hg hu htₛ)))
        (hc hL he hj ht hg hu htₛ)).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ha₀ := zero_le_one.trans ha
    linarith only [mul_le_mul_of_nonneg_left hs hB.le,mul_le_mul_of_nonneg_left hs hC.le,
      mul_le_mul_of_nonneg_right ha' ha₀,ha]
  · rw [← hh]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h₁ z))
  · rw [← hh]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (h₀ z))


end Touch
end Residual
end Critical.Trajectory.FirstContact.Outer
