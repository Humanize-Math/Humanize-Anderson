import Critical.ScoreNoiseLayer
import Critical.SeedField

/-!
# Clipped bare multiplication along a localized Gaussian line

At fixed earlier masks all previously inserted operators are independent
of the line coordinate. Their size is irrelevant to the variation bound.
The clipping is the one used in the physical initial operator.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Metric
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

structure Frozen (q : Parameters) (X : Type) [MeasurableSpace X] where
  ref : Kinetic
  previous : X → Operator
  symmetric : ∀ x (u v : UnitTorusL2), ⟪previous x u,v⟫_ℂ = ⟪u,previous x v⟫_ℂ
  measurable : ∀ u, Measurable (fun x => previous x u)
  rest : X → FieldSample
  field : Measurable rest
  profile : FieldSample
  center : UnitTorus
  radius : ℝ
  localized : ∀ y, radius ≤ dist y center → profile y = 0
  i : Cutoff
  B : ℝ
  mass : ℝ
  size : ∀ y, |coupling i.strength i.ε * (profile y).re| ≤ q.operatorRate

namespace Frozen
variable {q : Parameters} {X : Type} [MeasurableSpace X] (b : Frozen q X)

def line (z : X × ℝ) : FieldSample := b.rest z.1 + (z.2:ℂ) • b.profile

theorem line_measurable : Measurable b.line :=
  (b.field.comp measurable_fst).add
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)

def potential (z : X × ℝ) :=
  clampedPotential b.B b.i.strength b.i.ε (b.line z) -
    ContinuousMap.const UnitTorus (b.mass:ℂ)

def sample : Sample (X × ℝ) where
  ref := b.ref
  V z := b.previous z.1 - initialEffectivePotential b.B b.i.strength b.i.ε b.mass (b.line z)
  meas u := by
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    exact ((b.measurable u).comp measurable_fst).sub
      (((Seed.continuous_potential b.B b.i.strength b.i.ε b.mass).measurable.comp
        b.line_measurable).apply_continuousLinearMap u)
  symm z u v := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      inner_sub_left, inner_sub_right,b.symmetric]
    unfold initialEffectivePotential
    rw [torusMultiplication_symmetric _ (fun y => by simp [clampedPotential]) u v]

theorem sample_eq (x : X) (s : ℝ) :
    b.sample.V (x,s) = b.previous x - torusMultiplicationCLM (b.potential (x,s)) := rfl

theorem potential_diff (x : X) (s u : ℝ) (y : UnitTorus) :
    ‖b.potential (x,s) y - b.potential (x,u) y‖ ≤ q.operatorRate*|s-u| := by
  let g := coupling b.i.strength b.i.ε
  let r := b.B/b.i.ε^2
  let h (t : ℝ) := g*(b.line (x,t) y).re
  have he : h s - h u = g*(b.profile y).re * (s-u) := by
    simp only [h,line,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hd : |h s - h u| ≤ q.operatorRate * |s-u| := by
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (b.size y) (abs_nonneg _)
  rw [potential,potential,ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    sub_sub_sub_cancel_right]
  change ‖((max (-b.B/b.i.ε^2) (min r (h s)) : ℝ) : ℂ) -
    ((max (-b.B/b.i.ε^2) (min r (h u)) : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans hd
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ hd)
    rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans hd

theorem perturb (x : X) (s u : ℝ) :
    ‖b.sample.V (x,s) - b.sample.V (x,u)‖ ≤ q.operatorRate * |s-u| := by
  have hh : 0 ≤ q.operatorRate := (abs_nonneg _).trans (b.size 0)
  rw [b.sample_eq,b.sample_eq,sub_sub_sub_cancel_left,← map_sub,torusMultiplicationCLM_apply]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (mul_nonneg hh (abs_nonneg _))).mpr
  intro y
  rw [ContinuousMap.sub_apply,norm_sub_rev]
  exact b.potential_diff x s u y

theorem exterior {R : ℝ} (hr : b.radius+R ≤ q.reach) (x : X) (s u : ℝ)
    (y : UnitTorus) (hy : y ∉ ball b.center q.reach) :
    AgreeOn (b.sample.A (x,s)) (b.sample.A (x,u)) y R := by
  intro v hv
  have he : torusMultiplication (b.potential (x,s)) (v:UnitTorusL2) =
      torusMultiplication (b.potential (x,u)) (v:UnitTorusL2) := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (b.potential (x,s)) (v:UnitTorusL2),
      torusMultiplication_coe (b.potential (x,u)) (v:UnitTorusL2),hv] with z hs hu hz
    rw [hs,hu]
    by_cases h : z ∈ testing R y
    · have h₁ : dist y z ≤ R := by rw [dist_comm]; exact h
      have h₂ : q.reach ≤ dist y b.center := not_lt.mp hy
      have h₃ : b.radius ≤ dist z b.center := by
        linarith only [dist_triangle y z b.center,h₁,h₂,hr]
      have ha : b.line (x,s) z = b.line (x,u) z := by simp [line,b.localized z h₃]
      have hb : b.potential (x,s) z = b.potential (x,u) z := by
        simp only [potential,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,ha]
      rw [hb]
    · rw [hz h,mul_zero,mul_zero]
  rw [Screen.form,Screen.form,b.sample.apply,b.sample.apply,b.sample_eq,b.sample_eq,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,torusMultiplicationCLM_apply,
    torusMultiplicationCLM_apply,he]

def layer (p : Probes) (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t)
    (small wide : ℝ) (hp : ∀ i y, ‖p.p i y‖ ≤ 1) (hr : b.radius+max small wide ≤ q.reach) :
    Layer q X where
  pre := b.sample
  tests := p
  heat := a
  t := t
  positive := ht
  small := small
  wide := wide
  center := b.center
  normalized := hp
  perturb := b.perturb
  exterior := b.exterior hr

end Frozen
end Critical.ScoreNoise
