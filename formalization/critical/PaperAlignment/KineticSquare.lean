import Critical.ScoreRecovery
import PaperAlignment.KineticTightStrong

/-! The retained square for an arbitrary fixed upper energy bound. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance generalSquareUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Step
variable {b : Window} {δ α C : ℝ} (y : Step b δ)

def charge (u : UnitTorusDomain) :=
  b.t * (⟪Screen.corr b.a y.s u,(u:UnitTorusL2)⟫_ℂ).re

private theorem bounded_identity (v : UnitTorusDomain) :
    (⟪diagonal b.a y.d y.s v,y.p.step.R (diagonal b.a y.d y.s v)⟫_ℂ).re =
    (⟪diagonal b.a y.d y.s v,(v:UnitTorusL2)⟫_ℂ).re +
    (⟪(v:UnitTorusL2),y.p.effective (v:UnitTorusL2)⟫_ℂ).re := by
  rw [← y.p.solve,y.p.formula,inner_sub_left,Complex.sub_re,
    ←inner_conj_symm (y.p.state v) (diagonal b.a y.d y.s v),
    ←inner_conj_symm (v:UnitTorusL2) (diagonal b.a y.d y.s v),
    Complex.conj_re,Complex.conj_re]
  ring

theorem bounded_square (hd : 0 < δ) (u : UnitTorusDomain)
    (hu : ‖(u:UnitTorusL2)‖ = 1) (hC : b.t * Screen.form b.A u ≤ C) (v : UnitTorusDomain) :
    let D := (y.s:ℂ) • diagonal b.a y.d y.s v
    δ*(1-‖y.p.state v‖)^2 + 2*(⟪D,(u:UnitTorusL2)⟫_ℂ).re ≤
      y.ratio*(C + y.charge u) + (⟪D,(v:UnitTorusL2)⟫_ℂ).re +
        y.s * (⟪(v:UnitTorusL2),y.p.effective (v:UnitTorusL2)⟫_ℂ).re := by
  let T := diagonal b.a y.d y.s v
  have hs := y.p.step.pos
  have hh := y.p.step.square T u
  rw [y.bounded_identity,←y.p.solve] at hh
  have h₀ : (1-‖y.p.state v‖)^2 ≤ ‖(u:UnitTorusL2)-y.p.state v‖^2 := by
    have h := abs_norm_sub_norm_le (u:UnitTorusL2) (y.p.state v)
    rw [hu] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have h₁ := mul_le_mul_of_nonneg_left hh hs.le
  rw [mul_add,mul_sub,mul_add,←mul_assoc y.s (δ/y.s),mul_div_cancel₀ _ hs.ne'] at h₁
  have h₂ : y.s * Screen.form b.A u ≤ y.ratio * (C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (div_nonneg hs.le b.pos.le))
    rw [ratio,←mul_assoc,div_mul_cancel₀ _ b.pos.ne']
  have h₃ : y.ratio*y.charge u =
      y.s*(⟪Screen.corr b.a y.s u,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [ratio,charge,←mul_assoc,div_mul_cancel₀ _ b.pos.ne']
  unfold Screen.level at h₁
  dsimp only
  rw [inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,mul_add y.ratio,h₃]
  change δ*(1-‖y.p.state v‖)^2 + 2*(y.s*(⟪T,(u:UnitTorusL2)⟫_ℂ).re) ≤ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (y.before u) hs.le,
    mul_le_mul_of_nonneg_left h₀ hd.le]


end Step
end Critical.Shield.Alarm.Selection
