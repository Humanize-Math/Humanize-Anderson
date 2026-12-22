import Critical.AnnulusFreeGradientInsertion
import Critical.AnnulusFreeGradientBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientPricingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientPricingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientPricingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

theorem fee_monotone {k : ℕ} (d : H) (C : ℝ) (F : ℕ → ℝ)
    {r κ σ c : ℝ} {x y : UnitTorus}
    (hs : weightedEnergy κ r x (h.seedSheet π d) ≤ c*weightedEnergy σ r y (h.seedSheet π d))
    (hi : ∀ i < k, weightedEnergy κ r x (h.incidence π i z d) ≤
      c * weightedEnergy σ r y (h.incidence π i z d)) :
    h.weighted_fee π k z d κ r x C F ≤ c * h.weighted_fee π k z d σ r y C F := by
  unfold weighted_fee
  rw [mul_add,Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun i hii => ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg C)
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  rw [← mul_assoc,mul_left_comm c]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hi i (Finset.mem_range.mp hii)) hp) (Real.sqrt_nonneg _)

theorem fee_far {k : ℕ} (d : H) (C : ℝ) (F : ℕ → ℝ)
    {r κ : ℝ} (hk : 0 ≤ κ) (hr : 0 < r) (x y : UnitTorus) :
    h.weighted_fee π k z d κ r x C F ≤
      Real.exp (-κ*(dist x y/r)) * h.weighted_fee π k z d (-κ) r y C F :=
  h.fee_monotone π d C F (bill_change hk hr x y _) (fun _ _ => bill_change hk hr x y _)

theorem fee_direct {k : ℕ} (d : H) (C : ℝ) (F : ℕ → ℝ)
    {r κ : ℝ} (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) :
    h.weighted_fee π k z d κ r x C F ≤ |w.2.1.2.1| *‖π 0 d‖*Real.sqrt C +
      ∑ i ∈ Finset.range k, (fee) i * Spatial.Gate.energy (h.incidence π i z d) * Real.sqrt (F i) := by
  unfold weighted_fee
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((bill_energy hk hr x _).trans (h.seedSheet_energy π d)) (Real.sqrt_nonneg _))
    (Finset.sum_le_sum fun i _ => ?_)
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bill_energy hk hr x _) hp)
    (Real.sqrt_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
