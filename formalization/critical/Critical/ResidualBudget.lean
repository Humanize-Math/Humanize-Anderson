import Critical.ResidualSplit

/-! A quadratic majorant for the local Born terms. Each
summand has a second moment on the original sample space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsBudgetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def budget (γ c : ℝ) (f : H) (z : Ω) : ℝ :=
  ‖f‖^2 + ‖source φ W i y.S γ z f‖^2 + ‖drift y c f‖^2 +
    ‖source φ W i y.S γ z (wave φ W i y γ f z)‖^2

def charge (V J : ℝ) := 1+V+J^2+16*V^2

theorem charge_nn (hv : 0 ≤ V) (J : ℝ) : 0 ≤ charge V J := by unfold charge;positivity

variable {φ W i y}

theorem Controlled.price (h : Controlled φ W i y γ c A V J) (f : H) :
    Modulation.Energy P (budget φ W i y γ c f) (charge V J * ‖f‖^2) := by
  have hd : Fourth P (fun _ => drift y c f) (J^2*‖f‖^2) := by
    refine (fourth_const P (drift y c f)).price ?_
    rw [drift_norm,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg y.positive.le (abs_nonneg _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (h.mass.trans (mul_le_of_le_one_right h.nn h.small))
        (norm_nonneg _)) _
  have hb := mul_le_of_le_one_right h.cost h.small
  have hf := (h.raw.test f).price (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hs : Fourth P (fun z => source φ W i y.S γ z (wave φ W i y γ f z))
      (16*V^2*‖f‖^2) := by
    refine (h.toFree.second h.raw f).price ?_
    have ha := h.pos
    have hv := h.cost
    rw [show 16*V^2*‖f‖^2 = 16*V*(V*‖f‖^2) by ring]
    gcongr
  rw [charge,add_mul,add_mul,add_mul,one_mul]
  exact ((Modulation.Energy.add (fourth_const P f) hf).add hd).add hs

theorem Controlled.budget_pair (h : Controlled φ W i y γ c A V J) (_hw : 0 < w)
    (ht : y.S=w^2) (hf : Probe w x f) (hg : Probe w x' g)
    (hc : 0 ≤ C) (hm : Measurable X)
    (he : ∀ z, y.S*‖X z‖ ≤ 5*(C*Real.exp (-(κ*(R/w))))*
      (budget φ W i y γ c f z+budget φ W i y γ c g z)) :
    RMS P X (toll w (2560*C*charge V J) κ R) := by
  have hd := charge_nn h.cost J
  have hh := ((h.price f).add (h.price g)).scale
    (by positivity : 0 ≤ 5*(C*Real.exp (-(κ*(R/w)))))
  refine second_of hh hm he y.positive ?_
  rw [ht]
  have hl := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf.size 2)
    (pow_le_pow_left₀ (norm_nonneg _) hg.size 2)
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hd)
    (by positivity : 0 ≤ 5*(C*Real.exp (-(κ*(R/w)))))).trans_eq ?_
  unfold toll
  ring

end Residual

end Critical.Trajectory.FirstContact.Outer
