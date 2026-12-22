import Critical.TangentQuarticNear
import Critical.TangentQuarticInitial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDispatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option Elab.async false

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



variable {hj : j < s.grid.k} {F ρ q₀ α : ℝ} {h}

theorem DualPanel.dispatch (p : h.DualPanel hj z M C D₀ F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (n : ℕ)
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hsmall : D₀^2*α ≤ ρ)
    (hQ : q₀ * (σ₀) < τ → Crowded s j i Q α)
    (hT : remainderCost s F i j Q ≤ T) :
    restricted (h.feasible z q₀ (n+1) j) (h.fed z i j Q)/τ ≤
      blockFactor s C*wideFactor s*(restricted (h.feasible z q₀ n i) Q/(σ₀)) +
        (T + blockFactor s C * ρ * (Spatial.Gate.energy Q/(σ₀))) := by
  have hb := block_nonneg s C
  have hw := wide_nonneg s
  have he := energy_nn Q
  have hi' := restricted_nn (h.feasible z q₀ n i) Q
  have ht := s.grid.pos (i+1)
  rcases le_or_gt τ (q₀*(σ₀)) with hh|hh
  · have hwide : 1 ≤ wideFactor s := by
      have hm := Nat.cast_nonneg (α:=ℝ) ⌊A⌋₊
      exact one_le_pow₀ (by linarith only [mul_nonneg m.size.le hm])
    exact (p.close_link hp hi Q n hh hwide).trans
      (add_le_add le_rfl (hT.trans (le_add_of_nonneg_right (by positivity))))
  · refine (div_le_div_of_nonneg_right (restricted_le _ _) (s.grid.pos (j+1)).le).trans ?_
    refine (p.full.block hp hi Q hα (hQ hh)).trans ?_
    have hb' : blockFactor s D₀ * α ≤ blockFactor s C * ρ := by
      have he := q.setup.nonneg
      have hn := responseGain_nonneg m
      unfold blockFactor
      rw [mul_assoc _ (D₀^2),mul_assoc _ (C^2)]
      exact mul_le_mul_of_nonneg_left (hsmall.trans (le_mul_of_one_le_left hρ
        (one_le_pow₀ p.lower))) (by positivity)
    rw [add_comm]
    exact (add_le_add hT (mul_le_mul_of_nonneg_right hb' (by positivity))).trans
      (le_add_of_nonneg_left (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
