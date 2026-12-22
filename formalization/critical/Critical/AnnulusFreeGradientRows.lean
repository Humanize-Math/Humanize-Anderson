import Critical.SpatialFourthFeedback
import Critical.AnnulusFreeGradientRecursion
import Critical.AnnulusFreeGradientSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annFreeGradRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annFreeGradRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Alarm.OffBall.Collar (ratio ratio_large)
def scaleFraction (s : Gauge W φ m B A) (i j : ℕ) :=
  Real.sqrt (diameterAt s i) / Real.sqrt (diameterAt s j)
def scaleBound (q : Plan β) := ratio q.setup / (ratio q.setup - 1)

theorem scaleBound_pos (q : Plan β) : 0 < scaleBound q :=
  div_pos (zero_lt_one.trans (ratio_large _)) (sub_pos.mpr (ratio_large _))

theorem fraction_sum (s : Gauge W φ m B A) (hj : j < s.grid.k) :
    (∑ i ∈ Finset.range j, scaleFraction s i j) ≤ scaleBound q := by
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  unfold scaleFraction diameterAt
  rw [← Finset.sum_div,div_le_iff₀ ht]
  exact (preceding_sum s hj).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (s.grid.step j hj).1) (scaleBound_pos q).le)

def scaleGain (q : Plan β) (C : ℝ) (J : ℕ) :=
  (1+C*scaleBound q)^(J+1)

/-- The short-range links are summed using the true ratio of the two radii.
The long-range remainder alone pays the number of earlier scales. -/
theorem solve_radii {Q U masks : ℕ → C(UnitTorus,ℝ)} {V : ℕ → ℕ → C(UnitTorus,ℝ)}
    (hk : k ≤ s.grid.k) (hq : 1 ≤ q₀)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (ha : Spatial.Gate.Sparse masks (diameterAt s) k J (rangeFactor s) q₀)
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, V i j)
    (hu : ∀ j < k, Spatial.Gate.energy (U j) / diameterAt s j ≤ I)
    (hv : ∀ (n j : ℕ), j < k → ∀ i < j,
      restricted (zone masks (diameterAt s) (rangeFactor s) q₀ (n+1) j) (V i j) / diameterAt s j ≤
        C * scaleFraction s i j * (restricted (zone masks (diameterAt s)
          (rangeFactor s) q₀ n i) (Q i) / diameterAt s i) +
        (T + ρ*(Spatial.Gate.energy (Q i) / diameterAt s i)))
    (hs : scaleGain q C J*k*ρ ≤ 1/2) :
    ∀ j < k, Spatial.Gate.energy (Q j) / diameterAt s j ≤ 2*scaleGain q C J*(I+k*T) := by
  have ht (i : ℕ) (_hi : i < k) : 0 < diameterAt s i := s.grid.pos (i+1)
  have he (i j : ℕ) (hi : i < j) (hj : j < k) : diameterAt s i ≤ diameterAt s j :=
    s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk)
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  refine solve_summed (L:=fun i j => C * scaleFraction s i j)
    (zone masks (diameterAt s) (rangeFactor s) q₀)
    (mul_nonneg hC (scaleBound_pos q).le) hρ hI hT ht (fun _ _ => rfl)
    (fun j hj => ha.closed hq hd (fun t ht' => (ht t ht').le) he hj)
    ?_ ?_ hf hu hv hs
  · exact fun _ _ _ _ => mul_nonneg hC (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro j hj
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fraction_sum s (hj.trans_le hk)) hC

end Room
end Gauge
end Critical.Shield.Method.Vary
