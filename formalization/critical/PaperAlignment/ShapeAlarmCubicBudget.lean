import PaperAlignment.ShapeAlarmCubicPhysical
import Critical.TangentThirdMatch
import PaperAlignment.ShapeSolveSystem

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicBudget : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Cubic (System)
open scoped ComplexConjugate
open Outer Outer.Start Outer.Modulation Outer.Residual Outer.Residual.ThirdLocal
open Tangent.Cubic (triple_swap triple_tail FiniteSlot Price)
open TwoLoop.Physical
open Gauge.Shot (adjust shortAt sandwich remove_green channel_apply)
local notation "ν₁" => Seed.product P
variable {σ t C : ℝ}


open Tangent.Origin Gauge.Shot
variable {α g ℓ K : ℝ} {a₁ b₁ : ℝ} {Y : MatrixData}

theorem shape_angle_price (φ ψ : UnitTorusMollifier) (ht : 64 ≤ t) (hg : 0 < g)
    (ho : 1 ≤ 2*g*t^50) (he : Real.exp (-A) ≤ t^(-240:ℤ)) :
    angularCost φ ψ t A g ≤ (16+96*shapeCost φ ψ)*(g^4/t^2) := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le h₀
  have h₁ := zpow_le_zpow_right₀ h₀ (by decide : (-240:ℤ) ≤ -204)
  have h₂ : t^(-203:ℤ) = t*t^(-204:ℤ) := by
    conv_rhs => lhs;rw [← zpow_one t]
    rw [← zpow_add₀ hp.ne']
    rfl
  have h₃ := (zpow_le_zpow_right₀ h₀ (by decide : (-203:ℤ) ≤ -202)).trans
    (cubic_fee h₀ hg ho)
  rw [h₂] at h₃
  unfold angularCost
  have hd : 4 ≤ t := by linarith only [ht]
  linarith only [he,h₁,h₃,mul_le_mul_of_nonneg_right hd (show 0 ≤ t^(-204:ℤ) by positivity)]

theorem shape_mass_price (ht : 64 ≤ t) (hg : 0 < g)
    (ho : 1 ≤ 2*g*t^50) (he : Real.exp (-A) ≤ t^(-240:ℤ))
    (ha : |a₁| ≤ t^(-79:ℤ)) :
    |a₁| * thirdMassCost t A ≤ 16*(g^4/t^2) := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le h₀
  refine (mul_le_mul_of_nonneg_left (cubic_mass ht he) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_)
  rw [← zpow_add₀ hp.ne']
  exact (zpow_le_zpow_right₀ h₀ (by decide : (-79:ℤ) + -160 ≤ -202)).trans
    (cubic_fee h₀ hg ho)

theorem shape_Y_price (ht : 64 ≤ t) (he : Real.exp (-A) ≤ t^(-240:ℤ))
    (hs : Small t g ℓ) (ho : 1 ≤ 2*g*t^50) (hK : 2*K+2 ≤ t)
    (hY : ‖Y‖ ≤ K/200*g^2) :
    thirdMassCost t A * ‖Y‖ ≤ 8*(g^4/t^2) := by
  have hp := zero_lt_one.trans_le hs.unit
  have hg := hs.positive
  have h₀ : K/200 ≤ t^30 := by
    refine le_trans (b:=t) (by linarith only [hK,ht]) ?_
    simpa only [pow_one] using pow_le_pow_right₀ hs.unit (by decide : (1:ℕ) ≤ 30)
  have hy : ‖Y‖ ≤ g := by
    refine hY.trans ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans ?_)
    exact (show t^30*g^2 = g*(g*t^30) by ring).trans_le (mul_le_of_le_one_right hg.le hs.rate)
  refine (mul_le_mul_of_nonneg_right (cubic_mass ht he) (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right (cubic_power hs.unit hg ho 3 2 160 (by decide))
    hg.le).trans_eq (by ring)

theorem shape_match_price (φ ψ : UnitTorusMollifier) (ht : 64 ≤ t)
    (he : Real.exp (-A) ≤ t^(-240:ℤ)) (hs : Small t g ℓ)
    (ho : 1 ≤ 2*g*t^50) (hk : 0 ≤ K) (hK : 2*K+2 ≤ t)
    (ha : |a₁| ≤ t^(-79:ℤ)) (hb : |b₁| ≤ K*(g^2)^2) (hY : ‖Y‖ ≤ K/200*g^2)
    (hα : 41+96*shapeCost φ ψ ≤ α) :
    angularCost φ ψ t A g + |a₁| * thirdMassCost t A + |b₁/g| * (20*g^3) +
      thirdMassCost t A * ‖Y‖ ≤ α*g^3*(g*(t^2)⁻¹) := by
  have hh := shape_angle_price φ ψ ht hs.positive ho he
  have hm := shape_mass_price ht hs.positive ho he ha
  have hn := cubic_charge_noise ht hs hk hK
    (hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (sq_nonneg _)))
  have hy := shape_Y_price ht he hs ho hK hY
  have hp := mul_le_mul_of_nonneg_right hα (show 0 ≤ g^4/t^2 by positivity)
  refine le_trans ?_ (hp.trans_eq (by ring))
  linarith only [hh,hm,hn,hy]

end ShapeGauges
end Critical.Shield.Method.Vary
end
