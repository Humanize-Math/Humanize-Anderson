import PaperAlignment.ShapeAlarmCubicChannels
import Critical.TangentThirdSources

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicDebit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shield.RollingNoise.Six Outer.Residual.Touch
open Gauge.Shot (Paid Guard bounded_note)

theorem angular_clip (hg : Guard (c₀) A)
    (he : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A))
    (hr : ∃ R : (ℕ → Ω) → ℝ, Paid (ν₁) R (Real.exp (-100*A)) ∧ (∀ z, 0 ≤ R z) ∧
       ∀ᵐ z ∂ν₀, ‖h.fresh ψ z - h.fresh φ z‖^2 ≤ 4*(Real.exp (4*A))^2 + R z)
    (i j : I) : ClipFee (ν₁) (E₀) (angularBare p h i j) (Real.exp (-20*A)*tollWeight (c₀).S j) := by
  obtain ⟨R,hR,hn,hv'⟩ := hr
  have ha := hg.large
  have ht := toll_one (c₀).positive j
  have hh (z) : ‖angularBare p h i j z‖ ≤ Real.exp (2*A)*‖h.fresh ψ z - h.fresh φ z‖ := by
    rw [angular_bare,Outer.Residual.variation]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hg.state z i)
      (((h.fresh ψ z - h.fresh φ z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg.state z j)
        (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
    rw [two_mul,Real.exp_add]
    ring
  apply ClipFee.envelope (by linarith only [ha]) (h.safe_meas p.bound) he hR
  filter_upwards [hv'] with z hz'
  refine (pow_le_pow_left₀ (norm_nonneg _) (hh z) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hz' (sq_nonneg _)).trans ?_
  rw [mul_add]
  have h₀ : Real.exp (8*A) ≤ Real.exp (8*A)*tollWeight (c₀).S j :=
    le_mul_of_one_le_right (Real.exp_pos _).le ht
  apply add_le_add
  · refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2)
    have h₁ : 2 ≤ Real.exp (2*A) := by linarith only [ha,Real.add_one_le_exp (2*A)]
    have h₂ : Real.exp (2*A)*(2*Real.exp (4*A)) ≤ Real.exp (8*A) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,← Real.exp_add]
      congr 1;ring
    exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) h₂ 2)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_le_exp.mpr (by linarith only [ha] : 2*A ≤ 8*A)).trans h₀) 2) (hn z)

include hw in
theorem angular_debit (σ : ℝ) (hg : Guard (c₀) A)
    (he : AngularEarly h p.bound p.arc t)
    (hf : ∀ i j, InFourth (ν₁) (angularBare p h i j))
    (hq : ∀ i j, ClipFee (ν₁) (E₀) (angularBare p h i j) (Real.exp (-20*A)*tollWeight (c₀).S j))
    (hp : Price (c₀).S C (assembled (ν₁) (c₀).field (angularBare p h))) :
    Price (c₀).S (C+t^(-240:ℤ)+Real.exp (-A)) ((channels p h σ).readings (ν₀) (1,0,0,0)) := by
  let X : Bloc := (1,0,0,0)
  let Y := angularBare p h
  obtain ⟨G,hG,hr,ht⟩ := he
  let χ (i j : I) := (channels p h σ).change i j X
  have ha := hg.large
  have hb (i j : I) : χ i j =ᵐ[ν₀]
      (E₀).indicator (Y i j) - (E₀).indicator (angularPast p h i j) :=
    Filter.EventuallyEq.of_eq (angular_split_channel p h σ i j)
  have hx (i j : I) : Paid (ν₁) (fun z => ‖χ i j z-(Y-G) i j z‖^2)
      ((Real.exp (-18*A)*tollWeight (c₀).S j)^2) := by
    have hu := toll_one (c₀).positive j
    apply (hq i j).total (hb i j) (hr i j)
      ((Real.exp_le_exp.mpr (by linarith only [ha] : -100*A ≤ -20*A)).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le hu)) (Real.exp_pos _).le
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hu)
      have hh : 2 ≤ Real.exp (2*A) := by linarith only [ha,Real.add_one_le_exp (2*A)]
      exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add];congr 1;ring)
  have hh := channels_good p h hw σ
  have hh' (i j) : FiniteSlot (ν₀) (note (c₀).field i j) := hh.values i j
  rw [shape_readings_eq]
  have h₀ := debit_price hh' (bounded_note (p:=p) hg) (χ:=χ)
    (fun i j => hh.responses i j X) hf hG (Real.exp_pos _).le (c₀).positive hx hp ht
  exact h₀.weaken (add_le_add le_rfl (clip_numerical (by linarith only [ha]) (c₀).positive hg.low))

end ShapeGauges
end Critical.Shield.Method.Vary
end
