import Critical.SpatialFourthBlock
import Critical.SpatialFourthProbe
import Critical.TransitFixedRitz

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthRadiusInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

theorem entry_radius {A τ' t η d C R₀ : ℝ} (hA : 2 ≤ A)
    (ht : 0 < t) (hτ'' : τ' ≤ 1) (hη : 0 ≤ η) (hd : 0 < d)
    (hC : 0 < C) (hC' : C ≤ A) (hl : (4*(η+56)+4)/d ≤ R₀) :
    C*Real.exp (-d*(R₀*(⌊A⌋₊:ℝ)*t/t))*τ' < Real.exp (-(η+56)*A)^2 := by
  have hc : C < Real.exp A := by linarith only [hC',Real.add_one_le_exp A]
  have h₁ : A/2 ≤ (⌊A⌋₊:ℝ) := by linarith only [hA,Nat.lt_floor_add_one A]
  have h₂ : (4*(η+56)+4)*(A/2) ≤ R₀*d*(⌊A⌋₊:ℝ) :=
    mul_le_mul ((div_le_iff₀ hd).mp hl) h₁ (by linarith only [hA]) (by
      linarith only [hη,(div_le_iff₀ hd).mp hl])
  rw [mul_div_cancel_right₀ _ ht.ne']
  refine (mul_le_of_le_one_right (mul_pos hC (Real.exp_pos _)).le hτ'').trans_lt ?_
  refine (mul_lt_mul_of_pos_right hc (Real.exp_pos _)).trans_le ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [h₂,hA]



variable {d E θ : ℝ}
theorem entry_bound (hA : 0 < A)
    (hu : τ ≤ 1) (hf : ‖u‖ ≤ K)
    (hh : (2+4*(K^2/(δ₀) + 1))/(δ₀) ≤ A) :
    entryBound s j u (Real.exp (-(θ+56)*A)) ≤ Real.exp (-θ*A) := by
  have hd : 0 < δ₀ := hd₀
  have he : ‖u‖^2 * τ ≤ K^2 :=
    (mul_le_of_le_one_right (sq_nonneg _) hu).trans (pow_le_pow_left₀ (norm_nonneg _) hf _)
  have he' : (2+4*(‖u‖^2 * τ/(δ₀) + 1))/(δ₀) ≤ Real.exp (56*A) := by
    refine le_trans (div_le_div_of_nonneg_right (b:=2+4*(K^2/(δ₀)+1)) ?_ hd.le)
      (hh.trans (by linarith only [Real.add_one_le_exp (56*A),hA]))
    gcongr
  unfold entryBound
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
