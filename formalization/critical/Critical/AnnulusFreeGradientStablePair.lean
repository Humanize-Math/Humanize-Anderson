import Critical.AnnulusFreeGradientResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradStablePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local
variable {n : ℕ}

/-- Each paired test uses the same operator direction, computed at the
second sample. The earlier increments have already been summed. -/
def crossRate (h : s.Room w) (n j : ℕ) (z z' : ℕ → Ω) (d : Directions n) :=
  h.frozenRate j z 0 (h.frozenNoise (coord n) j z' d) + h.jitterSheet (coord n) j z d

variable {h}
theorem Resolved.cross (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hk : k ≤ s.grid.k) (d : Directions n) (j : ℕ) (hj : j < k) :
    h.crossRate n j z z' d = h.incoming (coord n) z d j +
      ∑ i ∈ Finset.range j, h.fed z i j (h.incidence (coord n) i z' d) := by
  have he (l : ℕ) : h.frozenRate j z 0 (perturbing (h.seedSheet (coord n) d) +
        ∑ i ∈ Finset.range l, s.update i (h.incidence (coord n) i z' d)) =
      h.frozenRate j z 0 (perturbing (h.seedSheet (coord n) d)) +
        ∑ i ∈ Finset.range l, h.fed z i j (h.incidence (coord n) i z' d) := by
    induction l with
    | zero => rw [Finset.sum_range_zero,Finset.sum_range_zero,add_zero,add_zero]
    | succ l ih =>
      rw [Finset.sum_range_succ,← add_assoc,h.frozen_mask_add (hj.trans_le hk),
        ih,Finset.sum_range_succ,← add_assoc]
      rfl
  rw [crossRate,(h₂ d).2 j hj.le,he,incoming,(h₁ d).2 0 (Nat.zero_le _),
    Finset.sum_range_zero,add_zero,add_right_comm]

theorem Resolved.moved_input (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hk : k ≤ s.grid.k) (d : Directions n) (j : ℕ) (hj : j < k) :
    h.movedInput n z z' d j = h.crossRate n j z z' d - h.incidence (coord n) j z' d := by
  rw [h₁.cross h₂ hk d j hj,(h₂ d).1 j hj,movedInput,Finset.sum_sub_distrib,
    add_sub_add_comm]

theorem moved_input_off (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hk : k ≤ s.grid.k) (d : Directions n) (j : ℕ) (hj : j < k)
    (x : UnitTorus) (hz : h.frozenMask j z x = 0) (hz' : h.frozenMask j z' x = 0) :
    h.movedInput n z z' d j x = 0 := by
  rw [h₁.moved_input h₂ hk d j hj,ContinuousMap.sub_apply,
    h.incidence_silent _ _ _ _ _ hz',crossRate,ContinuousMap.add_apply,
    h.frozen_inactive _ _ _ _ _ hz,h.jitter_inactive (j:=j) (π:=coord n)
      (z:=z) (d:=d) x hz,zero_add,sub_zero]

end Room
end Gauge
end Critical.Shield.Method.Vary
