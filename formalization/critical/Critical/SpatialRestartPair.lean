import Critical.SpatialRestartTail

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance spatialRestartPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 120000
open Collar Shot VaryMatrix

variable {x : UnitTorus} {R r : ℝ} {D : UnitTorusOperator}
local notation "H" => UnitTorusL2
local notation "Y" => UnitTorusDomain


variable {w κ : ℝ} {y : UnitTorus}


variable {C δ : ℝ} {a b : UnitTorus}

theorem Muted.far (h : Muted D x (14*r)) (hr : 0 < r) (ht : r ≤ 1) (u v : Y)
    (ha : dist x a ≤ r/16) (hb : dist x b ≤ r/16)
    (hw : 0 < w) (h₁ : w ≤ 1) (hk : 0 ≤ κ)
    (hu : ‖(u:H)‖ ≤ C) (hv : ‖(v:H)‖ ≤ C)
    (hu' : ‖Decay.weight (-Decay.radial a w κ) (u:H)‖ ≤ C)
    (hv' : ‖Decay.weight (-Decay.radial b w κ) (v:H)‖ ≤ C) :
    ‖⟪(u:H),D (v:H)⟫_ℂ‖ ≤ 2*Real.exp (-(κ/w*(r/24))) * C^2 * ‖D‖ := by
  obtain ⟨B,hB,hLayout⟩ := Profile.layouts
  obtain ⟨k,_,_,⟨p⟩⟩ := (hLayout (w:=r/B) (r:=r) (div_pos hr hB)
    (mul_div_cancel₀ _ hB.ne').le x).2
  have he := (cutoff_tail hr ht p u ha hw h₁ hk).trans
    (mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le)
  have he' := (cutoff_tail hr ht p v hb hw h₁ hk).trans
    (mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le)
  have hf := (p.τ.contract u).trans hu
  have hC := (norm_nonneg _).trans hu
  have heq : ⟪(u:H),D (v:H)⟫_ℂ =
      ⟪(u:H)-(p.τ.cut u:H),D (v:H)⟫_ℂ +
      ⟪(p.τ.cut u:H),D ((v:H)-(p.τ.cut v:H))⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,h.cut_pair hr ht le_rfl p u v,
      sub_zero,sub_add_cancel]
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul he ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _) (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hf ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he' (norm_nonneg _))) (norm_nonneg _) hC))).trans_eq ?_)
  ring

end Critical.Shield.Method.Vary.Gauge.Room
