import Critical.TransitFrozenCoupling
import Critical.SpatialFourthNoisePath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthComponentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthComponentsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthComponentsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


variable (h) (π : ℕ → H →L[ℝ] RealTorusL2)

def incoming (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (z : ℕ → Ω) (d : H) (j : ℕ) :=
  h.frozenRate j z 0 (h.frozenNoise π 0 z d) + h.jitterSheet π j z d

def fed (h : s.Room w) (z : ℕ → Ω) (i j : ℕ) (Q : C(UnitTorus,ℝ)) :=
  h.frozenRate j z 0 (s.update i Q)

theorem measured_components {k : ℕ} (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → ∀ d : H, ∀ j < k, h.incidence π j z d =
      h.incoming π z d j + ∑ i ∈ Finset.range j, h.fed z i j (h.incidence π i z d) := by
  have hh (i : ℕ) : ∀ᵐ z ∂ν₀, i < k → h.FrozenClean i z → ∀ d : H,
      h.frozenNoise π (i+1) z d = h.frozenNoise π i z d + s.update i (h.incidence π i z d) := by
    by_cases hi : i < k
    · exact (h.incidence_step π (hi.trans_le hk)).mono fun _ he _ => he
    · exact .of_forall fun _ hi' => (hi hi').elim
  filter_upwards [ae_all_iff.mpr hh] with z hz
  intro hs d j hj
  have he (r : ℕ) (hr : r ≤ j) :
      h.frozenRate j z 0 (h.frozenNoise π r z d) =
        h.frozenRate j z 0 (h.frozenNoise π 0 z d) +
          ∑ i ∈ Finset.range r, h.fed z i j (h.incidence π i z d) := by
    induction r with
    | zero => rw [Finset.sum_range_zero,add_zero]
    | succ r ih =>
      have hr' : r < k := (show r < j from hr).trans hj
      rw [hz r hr' (hs.2 r hr') d,h.frozen_mask_add (hj.trans_le hk),ih (Nat.le_of_succ_le hr),
        Finset.sum_range_succ,← add_assoc]
      rfl
  change h.frozenRate j z 0 (h.frozenNoise π j z d) + _ = _
  rw [he j le_rfl, add_right_comm]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
