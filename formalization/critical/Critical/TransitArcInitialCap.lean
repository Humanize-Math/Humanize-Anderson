import Critical.TransitArcEntryPrice
import Critical.ResidualTest

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstGaussianCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstGaussianCapTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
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
variable {j : ℕ} {R : ℝ} {a₀ b₀ : UnitTorus} {T₀ : Ω → Tape j}
open Shield.Method.Vary.Gauge

variable {N : ℝ} {Z₀ : Fin p₀.n → Fin p₀.n → Ω → ℂ} {Y : Ω → ℝ}


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {d c t : ℝ}

def underCap (B g : ℝ) (u : ℂ) : ℂ :=
  ((max (-B) (min B (g*u.re)) : ℝ) : ℂ)

theorem underCap_change (B d g h : ℝ) (u : ℂ) :
    ‖(d:ℂ) * (underCap B g u - underCap B h u)‖ ≤ |d*(g-h)| * ‖u‖ := by
  simp only [underCap,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg d)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · rw [sub_self,abs_zero]; positivity
  · rw [sub_self,abs_zero]; positivity
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

theorem underCap_size (hB : 0 ≤ B) (g : ℝ) (u : ℂ) :
    ‖underCap B g u‖ ≤ |g| * ‖u‖ := by
  have he : underCap B 0 u = 0 := by
    simp [underCap,min_eq_right hB,max_eq_right (neg_nonpos.mpr hB)]
  simpa only [he,sub_zero,Complex.ofReal_one,one_mul] using underCap_change B 1 g 0 u

theorem cap_test {V : C(UnitTorus,ℂ)} (z : Ω) (f : H)
    (hu : ∀ x, ‖V x‖ ≤ |d| * ‖φ.sample W i.ε z x‖) :
    ‖torusMultiplication V f‖ ≤ ‖freeNoise φ W i d z f‖ := by
  let F := φ.sample W i.ε z
  change ‖torusMultiplication V f‖ ≤ ‖(d:ℂ) • torusMultiplication F f‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe V f,torusMultiplication_coe F f,
    Lp.coeFn_smul (d:ℂ) (torusMultiplication F f)] with x he hl hm
  rw [he,hm,Pi.smul_apply,hl,norm_smul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _)

theorem cap_with_constant {V : C(UnitTorus,ℂ)} (z : Ω) (f : H) (c : ℝ)
    (hu : ∀ x, ‖V x‖ ≤ |d| * ‖φ.sample W i.ε z x‖) :
    ‖torusMultiplication (V - ContinuousMap.const UnitTorus (c:ℂ)) f‖ ≤
      ‖freeNoise φ W i d z f‖ + ‖(c:ℂ) • f‖ := by
  let D := ContinuousMap.const UnitTorus (c:ℂ)
  have he : torusMultiplication D f = (c:ℂ) • f := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe D f,Lp.coeFn_smul (c:ℂ) f] with x h₁ h₂
    rw [h₁,h₂]; rfl
  change ‖torusMultiplicationCLM (L:=1) (V-D) f‖ ≤ _
  rw [map_sub,ContinuousLinearMap.sub_apply,torusMultiplicationCLM_apply,
    torusMultiplicationCLM_apply,he]
  exact (norm_sub_le _ _).trans (add_le_add (cap_test φ W i z f hu) le_rfl)

def cellFee (D J : ℝ) := 512*(8*D^2*J^2+J^2)

theorem cap_fourth (hd : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2)
    (hm : Measurable U) (hf : ‖f‖ ≤ 16*i.ε^2)
    (hu : ∀ z, ‖U z‖ ≤ ‖freeNoise φ W i d z f‖ + ‖(c:ℂ) • f‖) :
    Fourth P U (512*(8*D^2*d^2+(c*i.ε^2)^2)) := by
  have hr := (source_covered φ W i 1 d hd).test f
  simp only [source,Complex.ofReal_one,one_smul] at hr
  refine (hr.combine (fourth_const P ((c:ℂ) • f)) hm hu).price ?_
  have hp := i.positive
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,amplitudeSq]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (sq_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp
  ring

end Residual
end Critical.Trajectory.FirstContact.Outer
