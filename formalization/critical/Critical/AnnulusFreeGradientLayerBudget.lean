import Critical.AnnulusFreeGradientOpPrice
import Critical.AnnulusFreeGradientProbe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradLayerBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem layerHeat_upper (s : Gauge W φ m B A)
    (hi : i < s.grid.k) (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hA : 2*periodHeat4Real_uniform.choose ≤ A) :
    layerHeat s i ≤ Real.exp (17*A) := by
  have he := s.pos
  have hs := s.grid.pos (i+1)
  have hn : (⌊A⌋₊:ℝ) ≤ Real.exp A :=
    (Nat.floor_le he.le).trans (by linarith only [Real.add_one_le_exp A])
  have ht := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hi)).trans hh
  have hu : (s.grid.t (i+1)/(⌊A⌋₊:ℝ)^2)⁻¹ ≤ Real.exp (8*A) := by
    rw [inv_div,show 8*A = A + A + 6*A by ring,Real.exp_add,Real.exp_add,
      ←sq,div_eq_mul_inv]
    rw [one_div] at ht
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) ht
      (inv_nonneg.mpr hs.le) (sq_nonneg _)
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  rw [sq (Real.exp _),← Real.exp_add,show 8*A + 8*A = 16*A by ring] at hv
  have hc : 2*periodHeat4Real_uniform.choose ≤ Real.exp A :=
    hA.trans (by linarith only [Real.add_one_le_exp A])
  have hd := periodHeat4Real_uniform.choose_spec.1
  unfold layerHeat Spatial.Gate.kernelPrice
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hv
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 16*A))) hd) ?_
  rw [←two_mul,←mul_assoc,mul_comm periodHeat4Real_uniform.choose,
    show 17*A = A + 16*A by ring,Real.exp_add A]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem range_upper (s : Gauge W φ m B A) (_hk : 0 < κ)
    (hκ : 2*κ*m.C ≤ 1) (ha : 8*κ ≤ A) :
    Real.exp (2*κ * rangeFactor s) ≤ Real.exp (2*A) ∧
      Real.exp (κ * rangeFactor s) ≤ Real.exp A := by
  have he := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg ⌊A⌋₊)
  have hu := Nat.floor_le s.pos.le
  unfold rangeFactor
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith only [he,hu,ha]

theorem compression_upper (s : Gauge W φ m B A) (hi : i < s.grid.k)
    (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hA : 2*periodHeat4Real_uniform.choose ≤ A) (hk : 0 < κ)
    (hκ : 2*κ*m.C ≤ 1) (ha : 8*κ ≤ A) {ξ : ℝ} (hξ : 22 ≤ ξ) :
    compressionPrice s i (2*κ) (Real.exp (-ξ*A)) ≤ Real.exp (-A) := by
  unfold compressionPrice
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (layerHeat_upper s hi hh hA)
    (range_upper s hk hκ ha).1 (Real.exp_pos _).le (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ s.pos.le,s.pos]

end Room
end Gauge
end Critical.Shield.Method.Vary
