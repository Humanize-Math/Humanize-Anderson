import Critical.AlarmWitness
import Critical.TensorSolve

/-! The retained square for the pre-insertion sample, including the
smoothed corrections. Earlier additions enter only via form order.
Both operators act on the original common domain. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {a : RealAxis.HeatSymbol} {A B : Hamiltonian} {s t δ : ℝ} {S : Set UnitTorus}

structure Stage (a : RealAxis.HeatSymbol) (A : Hamiltonian) (s δ : ℝ) where
  pos : 0 < s
  lower : Screen.Lower a (Screen.form A) s δ
  symm : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ
  R : UnitTorusOperator
  eqn : IsDomainInverse (Local.op a A s) R

theorem stage {Z : Type} [MeasurableSpace Z] (d : Sample Z) (ω : Z)
    (hs : 0 < s) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form (d.A ω)) s δ) :
    Nonempty (Stage a (d.A ω) s δ) := by
  obtain ⟨R,hr,_⟩ := d.solve ω (Screen.corr a s) (div_pos hs hd) (by
    intro u
    have hh := hg u
    rw [level_eq,Screen.mass] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hs] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    change _ ≤ s*(⟪Local.op a (d.A ω) s u,(u:UnitTorusL2)⟫_ℂ).re
    linarith only [hh])
  exact ⟨⟨hs,hg,d.symmetric ω,R,hr⟩⟩

namespace Stage
variable (d : Stage a A s δ)

theorem square (p : UnitTorusL2) (u : UnitTorusDomain) :
    2*(⟪p,(u:UnitTorusL2)⟫_ℂ).re - (⟪p,d.R p⟫_ℂ).re +
      δ/s*‖(u:UnitTorusL2)-d.R p‖^2 ≤ Screen.level a (Screen.form A) s u := by
  let v : UnitTorusDomain := ⟨d.R p,d.eqn.inDomain p⟩
  have he : Local.op a A s v = p := d.eqn.apply_inverse p
  have hx : (⟪Local.op a A s u,(v:UnitTorusL2)⟫_ℂ).re = (⟪p,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [Local.op_symm a s d.symm,he,← inner_conj_symm,Complex.conj_re]
  have hg := d.lower (u-v)
  rw [level_eq,Screen.mass,Submodule.coe_sub,map_sub,inner_sub_left,inner_sub_right,
    inner_sub_right,Complex.sub_re,Complex.sub_re,Complex.sub_re,hx,he] at hg
  rw [level_eq]
  change 2*(⟪p,(u:UnitTorusL2)⟫_ℂ).re - (⟪p,(v:UnitTorusL2)⟫_ℂ).re +
    δ/s*‖(u:UnitTorusL2)-(v:UnitTorusL2)‖^2 ≤ _
  linarith only [hg]

theorem compression (hd : 0 < δ) (S : Set UnitTorus) (p : UnitTorusL2) :
    Local.reading a A s S p ≤ (⟪p,d.R p⟫_ℂ).re/s := by
  apply div_le_div_of_nonneg_right _ d.pos.le
  apply csSup_le ⟨0,Local.zero a A s S p⟩
  rintro _ ⟨u,_,rfl⟩
  unfold Local.trial
  linarith only [d.square p u,mul_nonneg (div_nonneg hd.le d.pos.le)
    (sq_nonneg ‖(u:UnitTorusL2)-d.R p‖)]

def response (t : ℝ) (p : UnitTorusL2) := d.R (((t⁻¹:ℝ):ℂ) • p)

def test (t : ℝ) (u p : UnitTorusL2) :=
  2*(⟪p,u⟫_ℂ).re - (⟪p,d.response t p⟫_ℂ).re -
    t*(⟪(Screen.corr a s - Screen.corr a t) u,u⟫_ℂ).re

theorem retain (ht : 0 < t) (h : Low a B t δ S)
    (hi : ∀ u, Screen.form A u ≤ Screen.form B u) (p : UnitTorusL2) :
    d.test t h.u p + δ/(s/t)*‖(h.u:UnitTorusL2)-d.response t p‖^2 ≤ 6*δ := by
  have hb := mul_le_mul_of_nonneg_left (d.square (((t⁻¹:ℝ):ℂ) • p) h.u) ht.le
  rw [inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hb
  have he : ∀ x : ℝ, t*(t⁻¹*x) = x := fun x => mul_inv_cancel_left₀ ht.ne' x
  rw [mul_add,mul_sub,← mul_assoc, mul_comm t (2:ℝ),mul_assoc,he,he] at hb
  rw [test,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,
    show δ/(s/t) = t*(δ/s) by rw [div_div_eq_mul_div,mul_comm δ,mul_div_assoc]]
  have ha := h.energy
  have hc := mul_le_mul_of_nonneg_left (hi h.u) ht.le
  unfold response
  unfold Screen.level at hb ha
  linarith only [hb,ha,hc]

end Stage
end Critical.Shield.Alarm

