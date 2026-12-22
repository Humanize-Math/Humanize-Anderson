import Critical.OriginBeamTotal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamLiftTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem lift_eq (z : Ω) (f : H) :
    liftOp y z f = -y.G z (y.b.V z f) := by
  rw [liftOp,Contact.bare,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,map_neg]

theorem lift_meas (f : H) : Measurable (fun z => liftOp y z f) := by
  simp_rw [lift_eq]
  exact (measurable_operator_apply_random y.G
    (fun u => y.measurable.apply_continuousLinearMap u) (y.b.meas f)).neg

def beamPrice (A B C δ : ℝ) :=
  16*B/δ + 16*B*C + (A*statePrice B δ + 32*B^2*C)/δ

variable {y}

theorem Frame.lift {a : Contact (Tape j) δ} (h : Frame a w B C κ)
    (hu : Responsive a w A D κ) (ha : 0 ≤ A) (hd : 16 ≤ D) (hk : 0 < κ) :
    Beam (liftOp a) w (beamPrice A B C δ) D (κ/2) := by
  have hw := h.lower
  have ht := a.positive
  have hδ := a.pos
  have hb := h.cost
  have hc := h.price
  have hs : 0 ≤ statePrice B δ := by unfold statePrice; positivity
  have h₀ : 0 ≤ 16*B/δ := by positivity
  have h₁ : 0 ≤ 16*B*C := by positivity
  have h₂ : 0 ≤ (A*statePrice B δ+32*B^2*C)/δ := by positivity
  have h₃ : 16*B/δ ≤ beamPrice A B C δ := by unfold beamPrice; linarith only [h₁,h₂]
  have h₄ : 16*B*C ≤ beamPrice A B C δ := by unfold beamPrice; linarith only [h₀,h₂]
  have h₅ : (A*statePrice B δ+32*B^2*C)/δ ≤ beamPrice A B C δ := by
    unfold beamPrice; linarith only [h₀,h₁]
  have h₆ {x f} (hf : Probe w x f) (z) :
      ‖a.G z (a.b.V z f)‖ ≤ w^2*beamPrice A B C δ := by
    refine (((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 _).trans
      (mul_le_mul_of_nonneg_left (h.image z hf) (by positivity))).trans ?_
    rw [h.time]
    exact (le_of_eq (by ring : w^2/δ*(16*B) = w^2*(16*B/δ))).trans
      (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
  refine ⟨hw,by linarith only [hd],h₀.trans h₃,lift_meas a,?_,?_,?_⟩
  · intro x f hf u
    rw [lift_eq,norm_neg]
    exact h₆ hf u
  · intro x f hf u R hr
    let v := a.G u (a.b.V u f)
    have hR : 0 < R := (mul_pos (by linarith only [hd] : 0 < D) hw).trans_le hr
    refine ⟨-cut x R v,?_,?_,?_⟩
    · rw [← neg_one_smul ℂ]
      exact (cut_inside _ _ _).smul _
    · rw [norm_neg]
      exact (cut_norm _ _ _).trans (h₆ hf _)
    rw [lift_eq,neg_sub_neg,norm_sub_rev]
    refine (h.outer u hf R hR.le).trans ?_
    unfold toll
    rw [show w^2*C*Real.exp (-(κ*(R/w)))*(16*B) =
      w^2*(16*B*C)*Real.exp (-(κ*(R/w))) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
      (Real.exp_le_exp.mpr (by gcongr; linarith only [hk])) (by positivity)
      (mul_nonneg (sq_nonneg _) (h₀.trans h₃))
  intro x f hf R hr u v hm
  have hR := (mul_le_mul_of_nonneg_right hd hw.le).trans hr
  have hr' : 0 < R := by linarith only [hR,hw]
  have hh := h.delta u v hf (R := R/2) (by linarith only [hR]) ha (by
    intro g hg
    refine (hu (by linarith only [hr,hr'] : D*w ≤ 10*R) hm g
      (hg.mono (by linarith only [hr']))).trans ?_
    gcongr
    linarith only [hr'])
  have ht₀ := ((a.G v).le_of_opNorm_le (a.solve v).choose_spec.2 _).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [h.time] at ht₀
  rw [show liftOp a u f-liftOp a v f = state a u f-state a v f by
    rw [lift_eq,lift_eq,state,state]; abel,
    state_diff,← neg_sub (a.b.V u) (a.b.V v),ContinuousLinearMap.neg_apply,map_neg,norm_neg]
  refine ht₀.trans ?_
  unfold toll
  rw [show κ*(R/2/w) = κ/2*(R/w) by ring]
  exact (le_of_eq (by ring : w^2/δ*((A*statePrice B δ + 32*B^2*C)*Real.exp (-(κ/2*(R/w)))) =
    w^2*((A*statePrice B δ + 32*B^2*C)/δ)*Real.exp (-(κ/2*(R/w))))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (sq_nonneg _)) (by positivity))

end Residual
end Critical.Trajectory.FirstContact.Outer

