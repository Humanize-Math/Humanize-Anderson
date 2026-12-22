import Critical.AnnulusFreeGradientOpPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradTwinErrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Screen.CutHeat

theorem twin_heat_upper (s : Gauge W φ m B A)
    (hi : i < s.grid.k) (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hA : 2*periodHeat4Real_uniform.choose ≤ A) (ha : 64 ≤ A) :
    layerHeat s i ≤ Real.exp (14*A) := by
  have he := s.pos
  have hs := s.grid.pos (i+1)
  have hn : (⌊A⌋₊:ℝ) ≤ Real.exp (A/4) := by
    refine (Nat.floor_le he.le).trans ?_
    have hl := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (A/8)) 2
    rw [sq (Real.exp _),← Real.exp_add,show A/8+A/8=A/4 by ring] at hl
    nlinarith only [hl,ha,mul_le_mul_of_nonneg_right ha he.le]
  have ht := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hi)).trans hh
  have hu : (s.grid.t (i+1)/(⌊A⌋₊:ℝ)^2)⁻¹ ≤ Real.exp ((13/2)*A) := by
    rw [inv_div,show (13/2)*A = A/4 + A/4 + 6*A by ring,Real.exp_add,Real.exp_add,
      ←sq,div_eq_mul_inv]
    rw [one_div] at ht
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) ht
      (inv_nonneg.mpr hs.le) (sq_nonneg _)
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  rw [sq (Real.exp _),← Real.exp_add,show (13/2)*A + (13/2)*A = 13*A by ring] at hv
  have hc : 2*periodHeat4Real_uniform.choose ≤ Real.exp A :=
    hA.trans (by linarith only [Real.add_one_le_exp A])
  have hd := periodHeat4Real_uniform.choose_spec.1
  unfold layerHeat Spatial.Gate.kernelPrice
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hv
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 13*A))) hd) ?_
  rw [←two_mul,←mul_assoc,mul_comm periodHeat4Real_uniform.choose,
    show 14*A = A + 13*A by ring,Real.exp_add A]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le


structure ErrorBudget (h : s.Room w) (j : ℕ) (c F : ℝ) : Prop where
  vector : 4*c*F ≤ s.grid.t (j+1)
  seed : c*‖(h.channels 0 0).lift‖*F ≤ s.grid.t (j+1)
  previous : ∀ i < j, c*layerHeat s i*F ≤ Real.exp (-A)*s.grid.t (j+1)

theorem error_budget (h : s.Room w) (hj : j < s.grid.k)
    (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hl : ‖(h.channels 0 0).lift‖ ≤ Real.exp (7*A))
    (hA : 2*periodHeat4Real_uniform.choose ≤ A) (ha : 64 ≤ A)
    {ξ c : ℝ} (hξ : 22 ≤ ξ) (hc : 1 ≤ c) (hu : c ≤ Real.exp A) :
    h.ErrorBudget j c (Real.exp (-ξ*A)) := by
  have ht := s.grid.pos (j+1)
  have he := s.pos
  have hn := zero_le_one.trans hc
  have hs : Real.exp (-(6*A)) ≤ τ := by
    have hu := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans hh
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ ht).mp hu
  have h₀ : 4 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  have h₁ := mul_le_mul_of_nonneg_right hξ he.le
  constructor
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul h₀ hu hn (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ hs)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hl (norm_nonneg (h.channels 0 0).lift) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ hs)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]
  · intro l hl'
    have hb : 0 ≤ layerHeat s l := kernelPrice_nn _
    have hv := twin_heat_upper s (hl'.trans hj) hh hA ha
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hv hb (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
    simp only [← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]

end Room
end Gauge
end Critical.Shield.Method.Vary
