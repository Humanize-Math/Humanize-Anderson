import Critical.OriginTouchFields

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchTrialPortFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchTrialPortTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Method.Paths
variable {T' : Ω → Tape (j+1)} {π : Tape (j+1) → Tape j}
variable {φ W i y}

theorem negative_mass (T : Ω → Tape j) (hl : ∀ z, 1 ≤ Λ z)
    (hw : 0 < w) (hd : 8 ≤ D) (hm : y.S*|c-1| ≤ J) :
    Port T (fun z => Λ z^2) (fun _ => -drift y c) w (16*J) D κ := by
  have hj := (mul_nonneg y.positive.le (abs_nonneg _)).trans hm
  have hh {x f} (hf : Probe w x f) z :
      ‖(-drift y c) f‖ ≤ w^2*(16*J*Λ z^2) := by
    rw [ContinuousLinearMap.neg_apply,norm_neg,drift_norm]
    have hn := one_le_pow₀ (hl z) (n:=2)
    refine (mul_le_mul hm hf.size (norm_nonneg _) hj).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ J*w^2)]
  refine ⟨hw,hd,by positivity,fun _ => measurable_const,fun {_ _} hf z => hh hf z,?_,?_⟩
  · intro x f hf z R hr
    have hu := (mul_le_mul_of_nonneg_right hd hw.le).trans hr
    refine ⟨_,?_,hh hf z,?_⟩
    · rw [ContinuousLinearMap.neg_apply,← neg_one_smul ℂ]
      exact ((drift_inside y c hf.inside).mono (by linarith only [hu,hw])).smul _
    · rw [sub_self,norm_zero]
      unfold toll;positivity
  · intro x f hf R hr z u hu
    rw [sub_self,norm_zero]
    unfold toll;positivity

theorem leading_port (hp : Coordinate π) (ht : ∀ z, π (T' z) 0 = φ.sample W i.ε z)
    (hl : ∀ z, 1 ≤ Λ z) (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (h : Port T' Λ (surge y γ π) w B D κ) (hm : y.S*|c-1| ≤ J) :
    Port T' (fun z => Λ z^2)
      (fun z => stain y.S γ π z * surge y γ π z + -drift y c) w (3*B+16*J) D κ :=
  (h.push (stain_leaf hp ht hY)).plus (negative_mass T' hl h.lower h.radius hm)

theorem leading_eq {z : Ω} (ht : π (T' z) 0 = φ.sample W i.ε z) (y : Contact Ω δ)
    (γ c : ℝ) (f : H) :
    (stain y.S γ π (T' z)*surge y γ π (T' z) + -drift y c) f =
      (y.S:ℂ) • leading φ W i y γ c f z := by
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    stain_eq ht,surge_eq ht,leading,smul_sub,source,drift,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,sub_eq_add_neg]

theorem cancel_right (hw : 0 < w) {s : ℝ} (ht : s=w^2) (f g : H) :
    ((w^2:ℝ):ℂ)⁻¹ * ⟪f,(s:ℂ) • g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [ht,inner_smul_right,inv_mul_cancel_left₀ (by exact_mod_cast (sq_pos_of_pos hw).ne')]

theorem cancel_left (hw : 0 < w) {s : ℝ} (ht : s=w^2) (f g : H) :
    ((w^2:ℝ):ℂ)⁻¹ * ⟪(s:ℂ) • f,g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [ht,inner_smul_left,Complex.conj_ofReal,inv_mul_cancel_left₀ (by exact_mod_cast (sq_pos_of_pos hw).ne')]

def scalarCost (B C J : ℝ) :=
  let U := 16+B
  let V := 16*(1+C)
  4*U*(3*U)+4*(16+V)*(3*(16+V))+4*(3*V+16*J)*V+4*V*(3*V+16*J)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

