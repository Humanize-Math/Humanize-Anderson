import Critical.TangentThirdTypical
import Critical.TangentThirdStrength
import Critical.TangentThirdCrude

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3PatchGoodFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3PatchGoodTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Alarm Shield.Alarm.Mass
open Shield.Method.Vary.Gauge.Shot (Scale)
open Tangent.Origin (root hundred grows)
open scoped ENNReal
variable {x x' : UnitTorus} {R κ τ ε g : ℝ} {Λ : Ω → ℝ}

namespace ThirdLocal
variable {q d s b : ℝ} {a r ξ η l k : Op} {u v : H}

open Shield.Method.Vary.Gauge.Shot (liftOp)
open Born
variable {δ γ c : ℝ} (y : Contact Ω δ)
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "bare₀" => fun z => ((y.S:ℂ) • y.bare z : Op)
local notation "ξ₀" => source φ W i y.S γ
local notation "η₀" => source ψ W i y.S γ
local notation "K₀" => y.a.shortGreen y.s
local notation "F₀" => freeNoise φ W i γ
local notation "T₀" => freeNoise ψ W i γ

open Touch Shield.Method Shield.Method.Paths Start
variable {j : ℕ} {S : Ω → Tape (j+1)} {π π' : Tape (j+1) → Tape j}
  {p : Seed.Cover w} {y φ ψ W i} {U V Q : Ω → Op}

theorem closest (x : UnitTorus) (R : ℝ) (u : H)
    (hv : Inside v x (R/4)) : ‖u-cut x R u‖ ≤ ‖u-v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae x R u,Lp.coeFn_sub u (cut x R u),Lp.coeFn_sub u v,hv]
    with a h₁ h₂ h₃ h₄
  rw [h₂,h₃,Pi.sub_apply,Pi.sub_apply,h₁]
  by_cases hh : a ∈ Shield.testing (R/4) x
  · rw [Set.indicator_of_mem hh,sub_self,norm_zero]
    exact norm_nonneg _
  rw [Set.indicator_of_not_mem hh,h₄ hh]

structure ThirdSite (P : ProbabilityMeasure Ω) (T : Ω → Tape (j+1)) (Λ : Ω → ℝ)
    (y : Contact Ω δ) (t w D L κ R c : ℝ) : Prop where
  setup : Tuning P T Λ y t w D L κ
  small : Weak y t c
  mass : y.S*|c-1| ≤ (t^(-44:ℤ))^2
  distant : D ≤ R
  far : Scale t (-1600) (Real.exp (-(κ*R)))
  stable : Stable P T y.field t w D κ 899
  backLift : ∃ (M : Tape j → Op) (C : ℝ), Scale t 300 C ∧ Beam M w C D κ ∧
    ∀ z, M (back (T z)) = liftOp y z

def ClosedAt (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (y : Contact Ω δ) (γ c R : ℝ) (x : UnitTorus) (z : Ω) : Prop :=
  ∀ v, Inside v x R → y.bare z v = freeNoise φ W i γ z v - massDrift c v

def Clean (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (y : Contact Ω δ) (γ c w t R : ℝ) : Prop :=
  ∀ x : UnitTorus, Typical P t (-8200) (ClosedAt φ W i y γ c (R*w/4) x)

variable (h : ThirdSite P S Λ y t w D L κ R c)
include h

theorem ThirdSite.tail {z : Ω} (hf : Probe w x u) :
    ∃ v, Inside v x (R*w/4) ∧ ‖v‖ ≤ ‖liftOp y z u‖ ∧
      t^(1024:ℤ)*‖liftOp y z u-v‖ ≤ y.S*(t^(-44:ℤ))^2 := by
  have hw := h.setup.arrange.lower
  obtain ⟨M,C,hC,hb,he⟩ := h.backLift
  obtain ⟨v,hv,-,ht⟩ := hb.cut hf (back (S z)) (mul_le_mul_of_nonneg_right h.distant hw.le)
  rw [he,toll,mul_div_cancel_right₀ _ hw.ne'] at ht
  have hp := pure_rate (n:=1024) hC.big
  have hi := ((hp.mul hC).mul h.far).widen (by decide : (1024:ℤ)+300+(-1600) ≤ -44 + -44)
  refine ⟨cut x (R*w) (liftOp y z u),cut_inside _ _ _,cut_norm _ _ _,
    (mul_le_mul_of_nonneg_left ((closest _ _ _ hv).trans ht) hp.nn).trans ?_⟩
  have hh := hi.le
  rw [zpow_add₀ hC.pos.ne',← sq] at hh
  rw [h.setup.time]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

end ThirdLocal

end Residual
end Critical.Trajectory.FirstContact.Outer
