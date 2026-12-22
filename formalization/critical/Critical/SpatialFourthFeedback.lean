import Critical.SpatialFourthDispatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthFeedbackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthFeedbackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthFeedbackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def ActivePrefix (h : s.Room w) (z : ℕ → Ω) (k J : ℕ) (q₀ ρ : ℝ) :=
  Spatial.Gate.Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀ ∧
  ∀ j < k, ∀ i < j, q₀ * s.grid.t (i+1) < s.grid.t (j+1) →
    Crowded s j i (h.frozenMask i z) ρ

def FeedbackGain (s : Gauge W φ m B A) (C : ℝ) (k J : ℕ) :=
  (1+(k:ℝ)*(blockFactor s C * wideFactor s))^(J+1)

theorem solve_feedback (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (hk : k ≤ s.grid.k) (hp : RateProbes s K)
    (hq : 1 ≤ q₀) (hρ : 0 ≤ ρ) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (hg : FeedbackGain s C k J*k*(blockFactor s C*ρ) ≤ 1/2) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ ρ →
      (∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M C F) →
      ∀ d : H, (∀ j < k, Spatial.Gate.energy (h.incoming π z d j) / s.grid.t (j+1) ≤ I) →
      (∀ j < k, ∀ i < j, remainderCost s F i j (h.incidence π i z d) ≤ T) →
      ∀ j < k, Spatial.Gate.energy (h.incidence π j z d) / s.grid.t (j+1) ≤
        2*FeedbackGain s C k J*(I+k*T) := by
  filter_upwards [h.measured_components π hk] with z hz
  intro hs ha hb d hu hv
  have ht (i : ℕ) (_hi : i < k) : 0 < diameterAt s i := s.grid.pos (i+1)
  have he (i j : ℕ) (hi : i < j) (hj : j < k) : diameterAt s i ≤ diameterAt s j :=
    s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk)
  have hd : 0 ≤ rangeFactor s := by have hm := m.size; unfold rangeFactor; positivity
  have hl (j : ℕ) (hj : j < k) : h.feasible z q₀ (J+1) j = Set.univ :=
    ha.1.closed hq hd (fun t ht' => (ht t ht').le) he hj
  have hc := block_nonneg s C
  have hw := wide_nonneg s
  refine Spatial.Gate.solve (h.feasible z q₀) (mul_nonneg hc hw) (mul_nonneg hc hρ) hI hT ht
    (fun _ _ => rfl) hl (V:=fun i j => h.fed z i j (h.incidence π i z d)) (U:=h.incoming π z d)
    (Q:=fun j => h.incidence π j z d) (hz hs d) hu ?_ hg
  intro n j hj i hi
  exact (hb j hj).dispatch hp hi _ n hρ
    (fun hr => (ha.2 j hj i hi hr).support (h.incidence_silent π i z d)) (hv j hj i hi)

end Room
end Gauge
end Critical.Shield.Method.Vary
