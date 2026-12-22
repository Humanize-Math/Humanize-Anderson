import Critical.ResidualForm

/-! Compact localization of the Gaussian multiplication itself.
On the original real sample the multiplier of the discarded part
is pointwise bounded by the original multiplier. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsPatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsPatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def raw (γ : ℝ) (u : Tape j) : Op := (γ:ℂ) • torusMultiplication (u 0)

def proxy (K : Op) (γ c : ℝ) (f g : H) (u : Tape j) :=
  bilinear K (raw γ u) (massDrift c) f g

theorem proxy_meas (K : Op) (γ c : ℝ) (f g : H) :
    Measurable (proxy (j := j) K γ c f g) := by
  let G (u : FieldSample) := (γ:ℂ) • torusMultiplication u
  have hc : Continuous G := continuous_const.smul torusMultiplicationCLM.continuous
  have hh : Continuous (fun u => bilinear K (G u) (massDrift c) f g) := by
    unfold bilinear
    fun_prop
  exact hh.measurable.comp (measurable_pi_apply 0)

theorem real_patch {u : Tape j} (x : UnitTorus) (R : ℝ)
    (hu : ∀ a, (u 0 a).im = 0) (a : UnitTorus) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ splice x (12*R) R u 0 a = (r:ℂ)*u 0 a ∧
      (0 < R → a ∈ testing (12*R) x → r = 1) := by
  let r := max (0:ℝ) (min 1 ((12*R+R-dist a x)/R))
  refine ⟨r,le_max_left _ _,max_le zero_le_one (min_le_left _ _),?_,?_⟩
  · change (r:ℂ)*((u 0 a).re:ℂ) = _
    have hh : ((u 0 a).re:ℂ) = u 0 a := by apply Complex.ext <;> simp [hu a]
    rw [hh]
  · intro hR ha
    have hh : dist a x ≤ 12*R := ha
    have he : 1 ≤ (12*R+R-dist a x)/R := (le_div_iff₀ hR).mpr (by linarith only [hh])
    unfold r
    rw [min_eq_left he,max_eq_right zero_le_one]

theorem same_raw {u : Tape j} (hr : 0 < R) (hu : ∀ a, (u 0 a).im = 0)
    (hf : Inside f x (12*R)) (γ : ℝ) :
    raw γ u f = raw γ (splice x (12*R) R u) f := by
  let v := splice x (12*R) R u
  suffices hh : torusMultiplication (u 0) f = torusMultiplication (v 0) f from
    congrArg (fun b : H => (γ:ℂ) • b) hh
  apply Lp.ext
  filter_upwards [hf,torusMultiplication_coe (u 0) f,torusMultiplication_coe (v 0) f]
    with a ha hb hc
  obtain ⟨r,_,_,he,hi⟩ := real_patch x R hu a
  change v 0 a = _ at he
  rw [hb,hc,he]
  by_cases hh : a ∈ testing (12*R) x
  · rw [hi hr hh,Complex.ofReal_one,one_mul]
  · rw [ha hh,mul_zero,mul_zero]

theorem raw_diff {u : Tape j} (x : UnitTorus) (R : ℝ) (hu : ∀ a, (u 0 a).im = 0)
    (γ : ℝ) (f : H) :
    ‖(raw γ u - raw γ (splice x (12*R) R u)) f‖ ≤ ‖raw γ u f‖ := by
  let v := splice x (12*R) R u
  unfold raw
  rw [← smul_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    norm_smul,norm_smul,ContinuousLinearMap.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (u 0) f,torusMultiplication_coe (v 0) f,
    Lp.coeFn_sub (torusMultiplication (u 0) f) (torusMultiplication (v 0) f)] with a ha hb hc
  obtain ⟨r,hr,hr',he,_⟩ := real_patch x R hu a
  change v 0 a = _ at he
  rw [hc,Pi.sub_apply,ha,hb,he,mul_assoc,← one_sub_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr')]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr)

end Residual

end Critical.Trajectory.FirstContact.Outer
