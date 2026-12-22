import Critical.OriginTouchMassLocal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchTargetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchTargetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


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

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

def leadCost (V J : ℝ) := 2*(16*V^2+J^2)

def trialCost (V F₀ J : ℝ) :=
  1+256*(2*(1+V)+(2+32*V)*F₀+2*(leadCost V J+F₀))

def scaledLead (γ c : ℝ) (f : H) (z : Ω) :=
  (y.S:ℂ) • leading φ W i y γ c f z

variable {φ W i y ψ} {F₀ : ℝ}

theorem trial_one (hv : 0 ≤ V) (hf : 0 ≤ F₀) : 1 ≤ trialCost V F₀ J := by
  unfold trialCost leadCost
  apply le_add_of_nonneg_right
  positivity

theorem leading_fourth (h : Controlled φ W i y γ c E V J) (f : H) :
    Fourth P (scaledLead φ W i y γ c f) (leadCost V J*E^2*‖f‖^2) := by
  let T z := source φ W i y.S γ z (wave φ W i y γ f z)
  have he (z) : scaledLead φ W i y γ c f z = T z-drift y c f := by
    rw [scaledLead,leading,smul_sub];rfl
  have hh : Measurable T := measurable_operator_apply_random _ h.raw.meas (wave_meas φ W i y γ f)
  have hv := (point_fourth P f).image (measurable_const (a:=drift y c f))
    (mul_nonneg h.nn h.pos) (fun z => by
      rw [drift_norm]
      exact mul_le_mul_of_nonneg_right h.mass (norm_nonneg _))
  rw [funext he]
  exact ((h.toFree.second h.raw f).combine hv (hh.sub measurable_const)
    (fun z => norm_sub_le _ _)).price (le_of_eq (by unfold leadCost;ring))

theorem trial_cell (h : Joint φ ψ W i y γ c E V F₀ J) (ht : y.S=w^2)
    (ha : 0 < a) (he : E=a^2) (hf : Probe w x f) (hg : Probe w x' g) :
    RMS P (target φ W i y ψ γ c f g) (w^2*(trialCost V F₀ J*a)) := by
  obtain ⟨U,hu,h₁⟩ := pair_majorant (h.core.toFree.trial f)
    (h.core.toFree.action h.side.raw g) (inv_pos.mpr ha)
  obtain ⟨T,ht',h₂⟩ := pair_majorant (leading_fourth h.core f) (h.side.first g) zero_lt_one
  obtain ⟨Z,hz,h₃⟩ := pair_majorant (h.side.first f) (leading_fourth h.core g) zero_lt_one
  refine second_of ((hu.add ht').add hz) (measured_target φ ψ W i y γ c f g) ?_ y.positive ?_
  · intro z
    have hh : (y.S:ℂ)*target φ W i y ψ γ c f g z =
        ⟪lifted φ W i y γ f z,source ψ W i y.S γ z (lifted φ W i y γ g z)⟫_ℂ +
        ⟪scaledLead φ W i y γ c f z,wave ψ W i y γ g z⟫_ℂ +
        ⟪wave ψ W i y γ f z,scaledLead φ W i y γ c g z⟫_ℂ := by
      simp only [target,mul_add,scaledLead,source,ContinuousLinearMap.smul_apply,inner_smul_left,
        inner_smul_right,Complex.conj_ofReal]
    rw [← Real.norm_of_nonneg y.positive.le,← Complex.norm_real,← norm_mul,hh]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (h₁ z) (h₂ z))) (h₃ z))
  have hl := h.core.pos
  have hv := h.core.cost
  have hu₀ := h.side.cost
  have hL : 0 ≤ leadCost V J := by unfold leadCost;positivity
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) hf.size 2
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) hg.size 2
  have h₆ : E ≤ a := le_of_sq_le_sq (by rw [← he];exact pow_le_of_le_one hl h.core.small (by decide)) ha.le
  have h₇ := (pow_le_of_le_one hl h.core.small (show (2:ℕ) ≠ 0 by decide)).trans h₆
  have h₈ : a⁻¹*((2+32*V)*(F₀*E)*‖g‖^2) = (2+32*V)*F₀*a*‖g‖^2 := by rw [he];field_simp;ring
  rw [ht,inv_inv,h₈,inv_one,one_mul,one_mul,one_mul,one_mul]
  have h₉ := add_le_add h₄ h₅
  unfold trialCost
  linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ a*(2*(1+V))),
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (2+32*V)*F₀*a),
    mul_le_mul_of_nonneg_left
      (mul_le_mul h₆ h₉ (by positivity) ha.le) hu₀,
    mul_le_mul_of_nonneg_left
      (mul_le_mul h₇ h₉ (by positivity) ha.le) hL,show 0 ≤ w^4*a by positivity]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

