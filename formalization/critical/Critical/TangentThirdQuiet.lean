import Critical.TangentThirdCells
import Critical.OriginSize

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3QuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3QuietTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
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

def Quiet (P : ProbabilityMeasure Ω) (T : Ω → Op) (R K τ : ℝ) :=
  ∀ x : UnitTorus, ∃ E : Set Ω, MeasurableSet E ∧ (P : Measure Ω).real E ≤ τ ∧
    ∀ z ∉ E, ∀ {f : H}, Inside f x R → ‖T z f‖ ≤ K*‖f‖

open Shield (testing)

theorem local_noise (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i : Cutoff}, i.ε * (2*(φ.radius+3)) < 1 →
      ∀ {w g t R : ℝ}, 0 < w → 0 < g → 1 ≤ t → 0 ≤ R →
      Quiet P (source φ W i (w^2) g) R (w^2*(g*(66*(C/i.ε^2)*t)))
        ((2*R/i.ε+2)^4*(1026*Real.exp (-(t^2)))) := by
  obtain ⟨K,hK,hlip⟩ := φ.exists_lipschitz_bound
  let C := physicalNoiseScale φ.radius φ.bound K
  have hb := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hc : 0 < C := physicalNoiseScale_pos φ.radius_nonneg hb hK
  refine ⟨C,hc,?_⟩
  intro i hi w g t R hw hg ht hR x
  have hi' := i.positive
  let ξ (x : UnitTorus) (z : Ω) := (φ.sample W i.ε z x).re
  let E := {z | ∃ v ∈ Metric.closedBall x R, 66*(C/i.ε^2)*t < |ξ v z|}
  have hh := microscopicNoise_local_sup_tail hi' φ.radius_nonneg hb hK hi
    (by positivity : 0 ≤ R) x W φ.smooth.continuous.measurable φ.support φ.bounded hlip ξ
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

end Residual
end Critical.Trajectory.FirstContact.Outer
