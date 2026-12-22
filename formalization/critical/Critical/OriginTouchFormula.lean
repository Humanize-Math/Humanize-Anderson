import Critical.OriginTouchQuotient

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchFormulaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchFormulaTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

section Form
variable {k u d a b : Op}

theorem diagonal_step (k u d a b : Op) :
    polynomialStep k u u d d a b =
    (1+u*k)*a*(1+k*u)+(u*k*u-d)*(k*a)+(a*k)*(u*k*u-d) -
      (b+u*k*b+b*k*u) := by
  unfold polynomialStep
  noncomm_ring

def RealAdjoint (u : Op) := ∀ f g : H, ⟪u f,g⟫_ℂ = ⟪f,u g⟫_ℂ

theorem sandwich (hk : RealAdjoint k) (hu : RealAdjoint u) (hd : RealAdjoint d)
    (ha : RealAdjoint a) (b : Op) (f : H) :
    ⟪f,polynomialStep k u u d d a b f⟫_ℂ =
      ⟪f+k (u f),a (f+k (u f))⟫_ℂ +
      ⟪u (k (u f))-d f,k (a f)⟫_ℂ + ⟪k (a f),u (k (u f))-d f⟫_ℂ -
      (⟪f,b f⟫_ℂ+⟪k (u f),b f⟫_ℂ+⟪f,b (k (u f))⟫_ℂ) := by
  have hh (g : H) : ⟪f,(1+u*k) g⟫_ℂ = ⟪f+k (u f),g⟫_ℂ := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
      inner_add_left,inner_add_right,hk,hu]
  have hl (g : H) : ⟪f,(u*k*u-d) g⟫_ℂ = ⟪u (k (u f))-d f,g⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      inner_sub_left,inner_sub_right,hu,hk,hu,hd]
  rw [diagonal_step,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply,inner_sub_right,inner_add_right,inner_add_right,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hh,
    ContinuousLinearMap.mul_apply,hl]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_add_right]
  rw [hk (a f),ha,hk (u f),hu]

def trialEntry (k u d a : Op) (f : H) :=
  ⟪f+k (u f),a (f+k (u f))⟫_ℂ +
    ⟪u (k (u f))-d f,k (a f)⟫_ℂ + ⟪k (a f),u (k (u f))-d f⟫_ℂ

theorem trial_linear (k u d a b c : Op) (x y z : ℝ) (f : H) :
    trialEntry k u d ((x:ℂ) • a+(y:ℂ) • b-(z:ℂ) • c) f =
      (x:ℂ)*trialEntry k u d a f+(y:ℂ)*trialEntry k u d b f-(z:ℂ)*trialEntry k u d c f := by
  simp only [trialEntry,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

theorem mass_entry (k u : Op) (f : H) (x : ℝ) :
    let b : Op := (x:ℂ) • 1
    ⟪f,b f⟫_ℂ+⟪k (u f),b f⟫_ℂ+⟪f,b (k (u f))⟫_ℂ =
      (x:ℂ)*(⟪f,f⟫_ℂ + ⟪k (u f),f⟫_ℂ+⟪f,k (u f)⟫_ℂ) := by
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_smul_right,mul_add]

end Form
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

