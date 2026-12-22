import Critical.ResidualForm
import Critical.ResidualFast

/-! Propagation of one random multiplication. Truncating the
wave cannot enlarge the norm of the second multiplication. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsSupportTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}

open Shield (testing)

theorem free_inside (γ : ℝ) (z : Ω) (hf : Inside f x w) :
    Inside (freeNoise φ W i γ z f) x w := by
  rw [freeNoise,ContinuousLinearMap.smul_apply]
  apply Inside.smul
  filter_upwards [hf,torusMultiplication_coe (φ.sample W i.ε z) f] with a ha hh h
  rw [hh,ha h,mul_zero]

theorem source_inside (γ t : ℝ) (z : Ω) (hf : Inside f x w) :
    Inside (source φ W i t γ z f) x w :=
  (free_inside φ W i γ z hf).smul _

theorem drift_inside (c : ℝ) (hf : Inside f x w) :
    Inside (drift y c f) x w := by
  rw [drift,massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  exact (hf.smul _).smul _

theorem source_cut (t γ : ℝ) (z : Ω) (x : UnitTorus) (R : ℝ) (u : H) :
    ‖source φ W i t γ z (cut x R u)‖ ≤ ‖source φ W i t γ z u‖ := by
  let v := φ.sample W i.ε z
  have hh : ‖torusMultiplication v (cut x R u)‖ ≤ ‖torusMultiplication v u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae x R u,torusMultiplication_coe v (cut x R u),
      torusMultiplication_coe v u] with a ha hb hc
    rw [hb,hc,ha]
    by_cases h : a ∈ testing (R/4) x <;> simp [h]
    positivity
  simp only [source,freeNoise,ContinuousLinearMap.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (norm_nonneg _)

theorem wave_cut (h : Rapid (y.a.shortGreen y.s) w C κ) (hw : 0 < w)
    (ht : y.S=w^2) (hf : Inside f x w) (γ : ℝ) (z : Ω) (R : ℝ) :
    ‖wave φ W i y γ f z - cut x R (wave φ W i y γ f z)‖ ≤
      C*Real.exp (-(κ*(R/w)))*‖source φ W i y.S γ z f‖ := by
  rw [source,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg y.positive.le,ht]
  exact (h (free_inside φ W i γ z (hf.mono (by linarith only [hw] : w ≤ 2*w))) R).trans_eq
    (by ring)

end Residual

end Critical.Trajectory.FirstContact.Outer
