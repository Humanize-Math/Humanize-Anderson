import Critical.AnnulusFreeGradientTwinError
import Critical.AnnulusFreeGradientLinked
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Screen.CutHeat Tangent.Cylindrical.Channel
variable {γ c δ θ ξ : ℝ} {n : ℕ} {h}


structure ReadyPair (s : Gauge W φ m B A) (δ : ℝ) : Prop where
  scale : 64 ≤ A
  heat : 2*periodHeat4Real_uniform.choose ≤ A
  lift : sizeRate φ + sizeRate m.d.φ ≤ A
  number : ∀ j < s.grid.k, (j:ℝ)*Real.sqrt (1/Real.exp (δ*A)) ≤ 1
  small : ∀ j < s.grid.k, (j:ℝ)*Real.exp (-A) ≤ 1

private theorem twin_count {γ : ℝ} (hγ : 0 < γ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, 1 ≤ Real.exp (γ*A) ∧ L*A ≤ Real.exp (γ*A) := by
  filter_upwards [eventually_ge_atTop (4*L/γ^2),eventually_ge_atTop (0:ℝ)] with A ha hA
  have he := (div_le_iff₀ (by positivity : 0 < γ^2)).mp ha
  have hh : γ*A/2 ≤ Real.exp (γ*A/2) := by linarith only [Real.add_one_le_exp (γ*A/2)]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
  exact ⟨Real.one_le_exp_iff.mpr (by positivity),le_trans
    (by nlinarith only [mul_le_mul_of_nonneg_right he hA]) hs⟩


theorem ready_pair (φ : UnitTorusMollifier) (m : Method q.setup) (hd : 0 < δ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A}, ReadyPair s δ := by
  filter_upwards [eventually_ge_atTop (64:ℝ),
    eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate φ + sizeRate m.d.φ),
    twin_count (by positivity : 0 < δ/2) q.setup.loss.K,
    twin_count (by norm_num : (0:ℝ) < 1) q.setup.loss.K] with A ha hb hc hu hv s
  refine ⟨ha,hb,hc,?_,?_⟩
  · intro l hl
    have hh := (Nat.cast_le.mpr hl.le).trans (s.grid.count.trans hu.2)
    have he : Real.sqrt (1/Real.exp (δ*A)) = (Real.exp (δ/2*A))⁻¹ := by
      rw [one_div,Real.sqrt_inv,show δ*A = δ/2*A+δ/2*A by ring,Real.exp_add,
        ← sq,Real.sqrt_sq (Real.exp_pos _).le]
    rw [he,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hh
  · intro l hl
    have hh := (Nat.cast_le.mpr hl.le).trans (s.grid.count.trans hv.2)
    rw [one_mul] at hh
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hh

theorem ReadyPair.error (a : ReadyPair s δ) (hj : j < s.grid.k)
    (p : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hξ : 22 ≤ ξ) (hc : 1 ≤ c) (hu : c ≤ Real.exp A) :
    h.ErrorBudget j c (Real.exp (-ξ*A)) := by
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hl := p.lift 0 (Nat.zero_le _) 0
  refine error_budget h hj p.delay (hl.trans ?_) a.heat a.scale hξ hc hu
  rw [amplitudeRate,show 7*A = A + 6*A by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (a.lift.trans he) (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary
