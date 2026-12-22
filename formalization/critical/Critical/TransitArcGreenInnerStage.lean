import Critical.TransitArcGreenInside
import Critical.TransitArcGreenSpeed
import Critical.DecaySupportFlow
import Critical.CollarAnnulus
import Critical.TangentStartTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenInnerStageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain


variable {k n : ℕ} {x : UnitTorus} {z : ℕ → Ω} {r : ℝ}

theorem inside_stage (hk : k ≤ s.grid.k) (hj : j ≤ k)
    (ht : ∀ i, j ≤ i → i < k → s.grid.t k ≤ A^n*s.grid.t (i+1))
    (hr : 0 < r) (hu : r ≤ 1) (hs : 14*r+Real.sqrt (s.grid.t k) ≤ A^2*Real.sqrt (s.grid.t k))
    (he : h.Quiet k n x z) :
    Critical.Collar.Inside ((h.stage k).A (restore W z)) ((h.stage j).A (restore W z))
      (Critical.Collar.Profile.radius x r) := by
  intro u hv
  have hf : ∀ᵐ a ∂(volume : Measure UnitTorus), a ∉ testing (14*r) x → (u:UV) a = 0 := by
    filter_upwards [hv] with a ha hd
    exact ha (lt_of_not_ge (fun hh => hd (Critical.Collar.Profile.far_bound x hr hu a hh)))
  have ha (l) (hl : j ≤ l) (hl' : l ≤ k) :
      s.potentialAt l w z (u:UV) = s.potentialAt j w z (u:UV) := by
    induction l,hl using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have hz : s.update i (h.mask i z) (u:UV) = 0 := by
        apply (insert_support s i _ hf).2
        intro a hd
        have h₁ := Real.sqrt_le_sqrt (s.grid.increasing hl' hk)
        exact he i hl' (ht i hi hl') a ((show dist a x ≤ 14*r+Real.sqrt (s.grid.t (i+1)) from hd).trans
          (((add_le_add_left h₁ _).trans hs).trans (le_add_of_nonneg_right (by positivity))))
      rw [h.evolve,ContinuousLinearMap.add_apply,hz,add_zero,ih (Nat.le_of_succ_le hl')]
  rw [Sample.apply,Sample.apply,h.kinetic_stage,h.kinetic_stage,← h.potential,← h.potential,ha k hj le_rfl]

end Room
end Gauge
end Critical.Shield.Method.Vary
