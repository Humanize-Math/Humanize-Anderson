import Critical.AnnulusLeg
import Critical.TransitFrozenInput

/-! Differentiation of the frozen-reference decision on physical sample paths. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance transitFrozenLegSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitFrozenLegBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


structure FrozenLeg (h : s.Room w) (j : ℕ) (z : ℕ → Ω)
    (θ : ℕ → ℝ) (a : ℕ → ℕ → Ω) (D : Operator) : Prop where
  ne : ∀ᶠ n in atTop, θ n ≠ 0
  small : Tendsto θ atTop (𝓝 0)
  price : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    ‖h.frozenV j (a n)-h.frozenV j z‖ ≤ |θ n| * K
  slope : weak (fun n => (θ n)⁻¹ • (h.frozenV j (a n)-h.frozenV j z)) atTop D

def FrozenObserved (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) (z : ℕ → Ω) : Prop :=
  let f := (h.frozenV_factor hj).choose
  f (h.tape j z) = h.frozenV j z ∧
  Derivative f (h.tape j z) ((h.frozenInput π hj).grad.D (h.tape j z))

theorem frozen_observed (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.FrozenObserved π hj z :=
  (h.frozenInput π hj).value.and (h.frozenInput π hj).derivative

theorem frozen_leg (hj : j ≤ s.grid.k) (hz : h.FrozenObserved π hj z)
    (ha : ∀ n, h.FrozenObserved π hj (a n)) (ht : Tendsto θ atTop (𝓝 0))
    (ch : Chord θ (fun n => h.tape j (a n)) (fun _ => h.tape j z)
      (h.tape j z) (h.combined π j d)) :
    h.FrozenLeg j z θ a (h.frozenNoise π j z d) := by
  let f := (h.frozenV_factor hj).choose
  have hf : LipschitzWith (motionBudget s) f := (h.frozenV_factor hj).choose_spec.1
  have he : ∀ n, f (h.tape j (a n)) = h.frozenV j (a n) := fun n => (ha n).1
  have hx : f (h.tape j z) = h.frozenV j z := hz.1
  refine ⟨ch.ne,ht,⟨(motionBudget s:ℝ)*(‖h.combined π j d‖+1),by positivity,?_⟩,?_⟩
  · filter_upwards [ch.bound] with n hn
    rw [← he,← hx]
    exact (hf.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left hn
      (NNReal.coe_nonneg _)).trans_eq (by ring))
  have hh := weak_chord hf hz.2 ht ch
  simp only [he,hx] at hh
  rw [frozenNoise,dif_pos hj]
  exact hh

end Room

end Gauge
end Critical.Shield.Method.Vary
