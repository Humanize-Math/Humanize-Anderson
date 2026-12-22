import Critical.FastJetPrice
import Critical.FastBandCosine

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastBandCostSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastBandCostOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {V Y : ℝ → I → Ω → ℝ} {C E : ℝ}

theorem Oscillation.charge (h : Oscillation i j w t A B)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : HasSum (fun k => refVelocity t a s k*w k) E) : |E| ≤ ‖a‖*shellPrice A B :=
  finite_test hh fun J => (Finset.abs_sum_le_sum_abs _ _).trans (h.sum ht hu ha hs hA hB J)

theorem low_charge (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ k, Switched i j k → t*|w k| ≤ R) :
    |cosine (fun k => 2*metricSymbol (-a) k*free t a s k*w k) i j| ≤ ‖a‖*(1024*R) := by
  let f := fun k => 2*metricSymbol (-a) k*free t a s k*w k
  have he (k : I) (hk : Switched i j k) : |f k| ≤ ‖a‖*(1024*R) := by
    have hh := normal_green ht ha hs k
    unfold f
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hh.1,
      mul_assoc (2 * _),show ‖a‖*(1024*R) = 2*(512*‖a‖)*R by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk.cost a) zero_le_two)
      ((mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)).trans (h k hk))
      (mul_nonneg hh.1.le (abs_nonneg _)) (by positivity)
  have he₀ : f 0 = 0 := by simp [f,symbol_zero]
  change |cosine f i j| ≤ _
  rw [cosine,he₀,zero_sub,abs_div,abs_neg,abs_div,
    abs_of_pos (zero_lt_one.trans_le unit_range.1),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (by positivity) unit_range.1).trans ?_
  linarith only [he (direction i j) (Or.inl rfl),he (-direction i j) (Or.inr rfl),
    abs_add_le (f (direction i j)) (f (-direction i j))]

omit [IsProbabilityMeasure μ] in
theorem projected_charge (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : ∀ k, Integrable (V s k) μ) (hy : ∀ k, Integrable (Y s k) μ)
    (h : ∀ k, Switched i j k → t*|mean μ (V s) k| ≤ R)
    (hc : |cosine (mean μ (Y s)) i j| ≤ ‖a‖*C) :
    |cosine (mean μ (remainder a (free t a) V Y s)) i j| ≤ ‖a‖*(1024*R+C) := by
  have he : mean μ (remainder a (free t a) V Y s) =
      fun k => 2*metricSymbol (-a) k*free t a s k*mean μ (V s) k - mean μ (Y s) k := by
    funext k
    unfold mean remainder
    rw [integral_sub ((hv k).const_mul _) (hy k),integral_const_mul]
  rw [he,cosine_difference,mul_add]
  exact (abs_sub _ _).trans (add_le_add (low_charge ht ha hs h) hc)

namespace Safe
variable (h : Safe d t a M)
include h

theorem kinetic_charge (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : Oscillation i j (shell μ (vector d t (line a s)) (vector d t (line a s)) i j) t A B)
    (hh : ∀ k, Switched i j k → t*|mean μ (ordinary d t (line a s)) k| ≤ R) :
    |cosine (mean μ (remainder a (free t a) (fun u => ordinary d t (line a u))
      (energy d t a) s)) i j| ≤ ‖a‖*(1024*R+shellPrice A B) :=
  projected_charge h.origin.positive h.origin.small hs
    (fun k => (h.ordinaryMom k).int hs) (fun k => (h.energyMom k).int hs) hh
    (hc.charge h.origin.positive hu h.origin.small hs hA hB (h.energy_sum μ hs i j))

theorem mixed_charge (hp : Mark P) (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : Oscillation i j
      (shell μ (markedVector d t a P (line a s)) (vector d t (line a s)) i j) t A B)
    (hh : ∀ k, Switched i j k → t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ R) :
    |cosine (mean μ (remainder a (free t a) (fun u => tangentEntry d t a P (line a u))
      (markedEnergy d t a P) s)) i j| ≤ ‖a‖*(1024*R+2*shellPrice A B) := by
  refine projected_charge h.origin.positive h.origin.small hs
    (fun k => (h.tangentMom hp k).int hs) (fun k => (h.markedEnergyMom hp k).int hs) hh ?_
  refine finite_test (h.energy_mark_sum μ hp hs i j) fun J => ?_
  rw [← Finset.mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_left_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (hc.sum h.origin.positive hu h.origin.small hs hA hB J)) zero_le_two

end Safe
end Critical.LinearFlow.Meter

