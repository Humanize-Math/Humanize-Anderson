import Critical.ResidualApart
import Critical.AlarmTail
import Critical.ContactQuarterGap

/-! Compact restrictions at one quarter of the separation
radius, with a bound valid at the edge of a cell. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsCutTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Readout Decay Set
open Shield (testing)

def cut (x : UnitTorus) (R : ℝ) (u : H) :=
  restrictedTorusL2 (testing (R/4) x) measurableSet_closedBall u

theorem cut_ae (x : UnitTorus) (R : ℝ) (u : H) :
    ⇑(cut x R u) =ᵐ[ν] (testing (R/4) x).indicator u := by unfold cut;exact MemLp.coeFn_toLp _

theorem cut_inside (x : UnitTorus) (R : ℝ) (u : H) : Inside (cut x R u) x (R/4) := by
  filter_upwards [cut_ae x R u] with a ha h
  rw [ha,indicator_of_not_mem h]

theorem cut_norm (x : UnitTorus) (R : ℝ) (u : H) : ‖cut x R u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae x R u] with a ha
  by_cases hh : a ∈ testing (R/4) x <;> simp [ha,hh]

theorem cut_outside (x : UnitTorus) (R : ℝ) (u : H) :
    u - cut x R u = restrictedTorusL2 (testing (R/4) x)ᶜ measurableSet_closedBall.compl u := by
  have hh : ⇑(restrictedTorusL2 (testing (R/4) x)ᶜ measurableSet_closedBall.compl u)
      =ᵐ[ν] (testing (R/4) x)ᶜ.indicator u := MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [cut_ae x R u,Lp.coeFn_sub u (cut x R u),hh] with a ha hb hc
  rw [hb,hc,Pi.sub_apply,ha]
  by_cases h : a ∈ testing (R/4) x <;> simp [h]

def Rapid (M : Op) (w C κ : ℝ) : Prop :=
  ∀ {x : UnitTorus} {f : H}, Inside f x (2*w) → ∀ R : ℝ,
    ‖M f-cut x R (M f)‖ ≤ w^2*C*Real.exp (-(κ*(R/w)))*‖f‖

def fastCost (A κ : ℝ) := A * Real.exp (1+κ*(1+2*Real.pi*2))

theorem rapid (hw : 0 < w) (hu : w ≤ 1) (hk : 0 ≤ κ) (ha : 0 ≤ A)
    (ht : ∀ (x : UnitTorus) (R : ℝ) (u : H), ‖Decay.weight (Decay.shell x w κ R) (M u)‖ ≤
      A*w^2*‖Decay.weight (Decay.shell x w κ R) u‖) : Rapid M w (fastCost A κ) (κ/6) := by
  intro x f hf R
  let ψ := Decay.shell x w κ (R/4)
  have he : ∀ z ∈ (testing (R/4) x)ᶜ, 0 ≤ ψ z := by
    intro z hz
    exact (shell_zero x hw hu hk _ z (lt_of_not_ge hz)).symm.le
  have hc : ∀ z ∈ testing (2*w) x, ψ z ≤ 1+κ*(1+2*Real.pi*2)-(κ/6)*(R/w) := by
    intro z hz
    have hl := (screeningDistanceWeight_bounds x z hw hu hk).2
    have hh : screeningDistanceWeight x w κ z ≤ κ*(1+2*Real.pi*2) := by
      have hh : dist z x ≤ 2*w := hz
      refine (hl.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi)) w)
        (by positivity : 0 ≤ κ/w))).trans_eq ?_
      field_simp
      ring
    refine (cap_bound (screeningDistanceWeight x w κ z - (2*κ/3)*(R/4/w))).trans ?_
    rw [show (2*κ/3)*(R/4/w) = (κ/6)*(R/w) by ring]
    linarith only [hh]
  rw [cut_outside]
  have hh := norm_restricted_le_of_exponentialWeight ψ measurableSet_closedBall.compl he (M f)
  rw [neg_zero,Real.exp_zero,one_mul] at hh
  refine (hh.trans (ht x (R/4) f)).trans ((mul_le_mul_of_nonneg_left
    (norm_exponentialWeight_source_le ψ hc f hf) (by positivity : 0 ≤ A*w^2)).trans_eq ?_)
  rw [sub_eq_add_neg,Real.exp_add]
  unfold fastCost
  ring

end Residual

end Critical.Trajectory.FirstContact.Outer
