import FixedMass.PhysicalInitialRoughTail
import Critical.OriginBeamPost

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSpotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSpotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

open Shield (testing)

def lamp (B t : ℝ) (u : Tape j) : Op :=
  (t:ℂ) • torusMultiplication (clampedPotential B i.strength i.ε (u 0))

theorem lamp_spot (hb : 0 ≤ B) (ht : 0 < t) :
    Spot (lamp (j := j) i B t) (t*(B/i.ε^2)) := by
  have he : Continuous (clampedPotential B i.strength i.ε) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul (Complex.continuous_re.comp continuous_eval))))
  have h₀ : Measurable (fun u : Tape j =>
      torusMultiplication (clampedPotential B i.strength i.ε (u 0))) :=
    (torusMultiplicationCLM.continuous.comp he).measurable.comp (measurable_pi_apply 0)
  refine ⟨by positivity,fun f => ?_,?_,?_,?_⟩
  · exact ((continuous_const (y := (t:ℂ))).smul (continuous_id (X := H))).measurable.comp
      (h₀.apply_continuousLinearMap f)
  · intro u
    have hh := (torusMultiplication_norm_le (clampedPotential B i.strength i.ε (u 0))).trans
      ((ContinuousMap.norm_le _ (by positivity)).mpr (clampedPotential_abs_le hb _ _))
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    rw [lamp,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hh _) ht.le
  · intro x R f hf u
    rw [lamp,ContinuousLinearMap.smul_apply]
    apply Inside.smul
    filter_upwards [hf,torusMultiplication_coe (clampedPotential B i.strength i.ε (u 0)) f]
      with a ha hh h
    rw [hh,ha h,mul_zero]
  · intro x R f hf u v hm
    simp only [lamp,ContinuousLinearMap.smul_apply]
    congr 1
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (clampedPotential B i.strength i.ε (u 0)) f,
      torusMultiplication_coe (clampedPotential B i.strength i.ε (v 0)) f] with a ha hu hv
    rw [hu,hv]
    by_cases h : a ∈ testing R x
    · simp only [clampedPotential,ContinuousMap.coe_mk,hm 0 a h]
    · rw [ha h,mul_zero,mul_zero]

theorem lamp_le (hb : 0 ≤ B) (u : Tape j) (f : H) (z : Ω) (hu : u 0 = φ.sample W i.ε z) :
    ‖lamp i B t u f‖ ≤ ‖source φ W i t (coupling i.strength i.ε) z f‖ := by
  simp only [lamp,source,ContinuousLinearMap.smul_apply,norm_smul,hu]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let a := φ.sample W i.ε z
  let g := coupling i.strength i.ε
  let b := clampedPotential B i.strength i.ε a
  change ‖torusMultiplication b f‖ ≤ ‖(g:ℂ) • torusMultiplication a f‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe b f,torusMultiplication_coe a f,
    Lp.coeFn_smul (g:ℂ) (torusMultiplication a f)] with p hu hv hs
  rw [hu,hs,Pi.smul_apply,hv,smul_eq_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he : b p = (((b p).re:ℝ):ℂ) := by simp [b,clampedPotential]
  conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_clampedPotential_re_le hb _ _ _).trans
    ((abs_mul g (a p).re).trans_le (mul_le_mul_of_nonneg_left
      (Complex.abs_re_le_norm _) (abs_nonneg _)))

variable {φ W i y}

theorem Free.lamp_bound (h : Free φ W i y (coupling i.strength i.ε) A V) (hb : 0 ≤ B)
    (ht : Measurable T₀) (hu : ∀ z, T₀ z 0 = φ.sample W i.ε z) :
    Illuminated (P := P) T₀ (lamp i B y.S) (V*A) := by
  intro f
  refine ((h.raw.test f).image (((lamp_spot i hb y.positive).measurable f).comp ht)
    zero_le_one (fun z => ?_)).price (by rw [one_pow,one_mul])
  rw [one_mul]
  exact lamp_le φ W i hb _ _ _ (hu z)

end Residual
end Critical.Trajectory.FirstContact.Outer

