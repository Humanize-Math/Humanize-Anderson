import PaperAlignment.ShapeAlarmCubicBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicMatch : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Tangent.Origin Gauge.Shot Tangent.Match
open Tangent.Match.ShapeSolve (translate)
variable {α ℓ a₁ b₁ : ℝ} {Y : MatrixData}

theorem shape_trial_price (L : Bloc →ₗ[ℝ] (I → ℂ)) {M H g S : ℝ}
    (ht : Price S (H*M) (L (1,a₁,b₁,Y)))
    (hm : Price S H (L (0,1,0,0)))
    (hn : Price S H (L (0,0,g,0)))
    (hk : ∀ u, Price S (H*‖u‖) (L (0,0,0,u)))
    (x : Bloc) : Price S (H*Readings.size M x) (L (translate Y (Tangent.Match.trial a₁ b₁ g x))) := by
  have he : translate Y (Tangent.Match.trial a₁ b₁ g x) =
      x.1 • (1,a₁,b₁,Y) + x.2.1 • (0,1,0,0) + x.2.2.1 • (0,0,g,0) +
      ((0,0,0,x.2.2.2) : Bloc) := by
    simp [translate,Tangent.Match.trial,Prod.smul_mk,mul_comm]
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  refine ((((ht.scale x.1).add (hm.scale x.2.1)).add (hn.scale x.2.2.1)).add
    (hk x.2.2.2)).weaken ?_
  rw [Readings.size,Tangent.expense,abs_of_nonneg (norm_nonneg _)]
  exact le_of_eq (by ring)

variable {p h} in
theorem ShapeTerms.initial (r : ShapeTerms p h σ t)
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (ht : 64 ≤ t)
    (he : Real.exp (-A) ≤ t^(-240:ℤ))
    (hs : Small t w.2.1.2.1 ℓ) (ho : 1 ≤ 2*w.2.1.2.1*t^50)
    (hc : 0 ≤ C) (hC : 2*C+2 ≤ t)
    (ha : |a₁| ≤ t^(-79:ℤ)) (hb : |b₁| ≤ C*(w.2.1.2.1^2)^2)
    (hY : ‖Y‖ ≤ C/200*w.2.1.2.1^2)
    (hα : 41+96*shapeCost φ ψ ≤ α) (hα' : 20 ≤ α) :
    let γ := w.2.1.2.1
    ∀ x : Bloc, Price (c₀).S (α*γ^3*Readings.size (γ*(t^2)⁻¹) x)
      ((ShapeGauges.channels p h σ).readings (ν₀) (translate Y (Tangent.Match.trial a₁ b₁ γ x))) := by
  intro γ
  have hg : 0 < γ := hs.positive
  obtain ⟨L,hL⟩ := (ShapeGauges.channels_good p h hw σ).linear
  have hp := r.angle
  have hm := r.mass
  have hn := r.noise
  have hk := r.kinetic
  rw [← funext hL] at hp hm hn hk
  have hh : thirdMassCost t A ≤ α*γ^3 := by
    have hu := zpow_le_zpow_right₀ hs.unit (by decide : (-160:ℤ) ≤ -150)
    have h₁ : t^(-150:ℤ) ≤ 8*γ^3 := by
      simpa only [pow_zero,inv_one,mul_one,show (2:ℝ)^3=8 by norm_num] using
        cubic_power hs.unit hg ho 3 0 150 (by decide)
    exact (cubic_mass ht he).trans (hu.trans (h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hα']) (by positivity))))
  have h₃ : Price (c₀).S (20*γ^3) (L (0,0,γ,0)) := by
    have h₀ : (0,0,γ,0) = (2*γ)⁻¹ • ((0,0,2*γ^2,0) : Bloc) := by
      simp [Prod.smul_mk]
      field_simp
      ring
    rw [h₀,map_smul]
    refine (hn.scale _).weaken ?_
    rw [abs_of_pos (by positivity : 0 < (2*γ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (cubic_noise ht hg ho he) (by positivity)).trans_eq ?_
    field_simp
    ring
  intro x
  rw [← hL]
  refine shape_trial_price L ?_ (hm.weaken hh) (h₃.weaken
      (mul_le_mul_of_nonneg_right hα' (by positivity)))
    (fun u => (price_rescale L hk u).weaken (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) x
  have h₀ : (1,a₁,b₁,Y) = (1,0,0,0) + a₁ • (0,1,0,0) + (b₁/γ) • (0,0,γ,0) +
      ((0,0,0,Y) : Bloc) := by
    simp [Prod.smul_mk,hg.ne']
  rw [h₀,map_add,map_add,map_add,map_smul,map_smul]
  exact (((hp.add (hm.scale a₁)).add (h₃.scale (b₁/γ))).add (price_rescale L hk Y)).weaken
    (shape_match_price φ ψ ht he hs ho hc hC ha hb hY hα)

end ShapeGauges
end Critical.Shield.Method.Vary
end
