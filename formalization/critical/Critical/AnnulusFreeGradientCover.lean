import Critical.AnnulusFreeGradientSlice
import Critical.AnnulusFreeGradientSum
import Critical.AnnulusFreeGradientCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

def widthPrice (hk : 0 < κ) (C T : ℝ) :=
  Real.sqrt (Real.sqrt (densityPrice hk C) * Real.sqrt T)

theorem slice_fee {G : ℝ} (hj : k ≤ s.grid.k) (hr : 0 < r)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (T : ℝ) (hG : 0 ≤ G) (E : ℕ → ℝ)
    (hE : ∀ i < k, q.setup.M / s.grid.t (i+1) * E i ≤ G) :
    (∑ i ∈ Finset.range k, q.setup.M / s.grid.t (i+1) * E i *
      Real.sqrt (sparsePrice s k hk r b C T i)) ≤
      G * (widthPrice hk C T * (radiusPrice q.setup * r)) := by
  have hn : 0 ≤ widthPrice hk C T := Real.sqrt_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (visible_sum hj hr hb hb' ht) hn) hG)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sqrt_sparsePrice hk hr hb hc]
  exact mul_le_mul_of_nonneg_right (hE i (Finset.mem_range.mp hi))
    (mul_nonneg hn (visible_positive hr (zero_lt_one.trans_le hb)).le)

def packageCost (s : Setup β) (hk : 0 < κ) (r C T U D G : ℝ) :=
  D * Real.sqrt U + G * (widthPrice hk C T * (radiusPrice s * r))

theorem package_fee (hj : k ≤ s.grid.k) (hr : 0 < r)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) {D G Z d : ℝ} (hG : 0 ≤ G) (hZ : 0 ≤ Z) (E : ℕ → ℝ)
    (hd : d ≤ D*Z) (hE : ∀ i < k, q.setup.M / s.grid.t (i+1) * E i ≤ G*Z) :
    d * Real.sqrt U +
      (∑ i ∈ Finset.range k, q.setup.M / s.grid.t (i+1) * E i *
      Real.sqrt (sparsePrice s k hk r b C T i)) ≤ packageCost q.setup hk r C T U D G * Z := by
  refine (add_le_add (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg U))
    (slice_fee hj hr hb hb' hc ht hk T (mul_nonneg hG hZ) E hE)).trans_eq ?_
  unfold packageCost
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
