import Critical.TransitArcCellResolvent
import Critical.OriginTouchRemainder

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance firstCellTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance firstCellTailTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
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
local notation "Z₀" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Z₀}
variable {V S W : Z₀ → Op}


variable {S₀ S₁ Q : Op} {d h τ J : ℝ}

def tailPart (x : UnitTorus) (R : ℝ) (u : H) := u-cut x R u

theorem tailPart_sub (x : UnitTorus) (R : ℝ) (u v : H) :
    tailPart x R (u-v) = tailPart x R u - tailPart x R v := by
  rw [tailPart,tailPart,tailPart,Touch.cut_sub,sub_sub_sub_comm]

theorem tailPart_smul (x : UnitTorus) (R : ℝ) (u : H) (a : ℂ) :
    tailPart x R (a • u) = a • tailPart x R u := by
  rw [tailPart,tailPart,smul_sub]
  congr 1
  apply Lp.ext
  filter_upwards [cut_ae x R (a • u),cut_ae x R u,Lp.coeFn_smul a (cut x R u),
    Lp.coeFn_smul a u] with y h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,h₂]
  by_cases h : y ∈ Shield.testing (R/4) x
  · rw [Set.indicator_of_mem h,h₄,Pi.smul_apply,Set.indicator_of_mem h]
  · simp [h]

theorem tailPart_norm (x : UnitTorus) (R : ℝ) (u : H) : ‖tailPart x R u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae x R u,Lp.coeFn_sub u (cut x R u)] with y h₁ h₂
  rw [tailPart,h₂,Pi.sub_apply,h₁]
  by_cases h : y ∈ Shield.testing (R/4) x <;> simp [h]

theorem tailPart_approx (x : UnitTorus) (R d : ℝ) (u v g : H) :
    ‖tailPart x R u‖ ≤ ‖u - (d:ℂ) • (v-g)‖ +
      |d| * (‖tailPart x R v‖ + ‖tailPart x R g‖) := by
  let a := (d:ℂ) • (v-g)
  have hh := norm_sub_le_norm_sub_add_norm_sub (tailPart x R u) (tailPart x R a) 0
  rw [sub_zero,sub_zero,← tailPart_sub] at hh
  refine hh.trans ?_
  refine add_le_add (tailPart_norm _ _ _) ?_
  rw [show a = (d:ℂ) • (v-g) from rfl,tailPart_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,tailPart_sub]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)

def Approximable (Q : Op) (w J C κ τ : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ τ →
    ∃ (S₀ S₁ : Op) (d : ℝ), Rapid S₀ w C κ ∧ Rapid S₁ w C κ ∧ |d| ≤ 1/h ∧
      ∀ f : H, ‖Q f - (d:ℂ) • (S₁ f - S₀ f)‖ ≤ w^2*J*h*‖f‖

end Residual
end Critical.Trajectory.FirstContact.Outer
