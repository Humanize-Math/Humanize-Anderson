import Critical.AnnulusFreeGradientSteady
import Critical.AnnulusFreeGradientTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradResolvedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Resolved (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) :=
  ∀ d : Directions n,
    (∀ j < k, h.incidence (coord n) j z d =
      h.incoming (coord n) z d j +
        ∑ i ∈ Finset.range j, h.fed z i j (h.incidence (coord n) i z d)) ∧
    ∀ l ≤ k, h.frozenNoise (coord n) l z d = perturbing (h.seedSheet (coord n) d) +
      ∑ i ∈ Finset.range l, s.update i (h.incidence (coord n) i z d)

theorem resolved_safe (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → h.Resolved n k z := by
  filter_upwards [h.measured_components (coord n) hk,h.telescope_noise (coord n) hk] with z hr hs
  intro hz d
  rw [← h.frozenSafe_eq hk] at hz
  have he := h.frozenSafe_good hz
  exact ⟨hr he d,hs he d⟩

def ActiveLinks (h : s.Room w) (k : ℕ) (z z' : ℕ → Ω) (κ C ρ : ℝ) :=
  ∀ j < k, ∀ i < j, ∀ Q : C(UnitTorus,ℝ),
    (∀ y, h.frozenMask i z y = 0 → h.frozenMask i z' y = 0 → Q y = 0) →
      h.LinkEntry z i j Q κ C ρ

theorem fed_add (hj : j < s.grid.k) (z : ℕ → Ω) (i : ℕ) (Q U : C(UnitTorus,ℝ)) :
    h.fed z i j (Q+U) = h.fed z i j Q + h.fed z i j U := by
  rw [fed,map_add,h.frozen_mask_add hj]
  rfl

def movedInput (h : s.Room w) (n : ℕ) (z z' : ℕ → Ω) (d : Directions n) (j : ℕ) :=
  h.incoming (coord n) z d j - h.incoming (coord n) z' d j +
    ∑ i ∈ Finset.range j,
      (h.fed z i j (h.incidence (coord n) i z' d) -
       h.fed z' i j (h.incidence (coord n) i z' d))

variable {h}
theorem Resolved.difference (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hk : k ≤ s.grid.k) (d : Directions n) (j : ℕ) (hj : j < k) :
    h.incidence (coord n) j z d - h.incidence (coord n) j z' d =
      h.movedInput n z z' d j + ∑ i ∈ Finset.range j,
        h.fed z i j (h.incidence (coord n) i z d - h.incidence (coord n) i z' d) := by
  rw [(h₁ d).1 j hj,(h₂ d).1 j hj,movedInput,add_sub_add_comm,add_assoc,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm (_ - _),← add_sub_assoc,← h.fed_add (hj.trans_le hk),sub_add_cancel]

theorem ActiveLinks.one (ha : h.ActiveLinks k z z' κ C ρ) (j : ℕ) (hj : j < k)
    (i : ℕ) (hi : i < j) (d : Directions n) :
    h.LinkEntry z i j (h.incidence (coord n) i z d) κ C ρ :=
  ha j hj i hi _ (fun y hy _ => h.incidence_silent _ i z d y hy)

theorem ActiveLinks.both (ha : h.ActiveLinks k z z' κ C ρ) (j : ℕ) (hj : j < k)
    (i : ℕ) (hi : i < j) (d : Directions n) :
    h.LinkEntry z i j (h.incidence (coord n) i z d - h.incidence (coord n) i z' d) κ C ρ := by
  refine ha j hj i hi _ ?_
  intro y hy hy'
  rw [ContinuousMap.sub_apply,h.incidence_silent _ i z d y hy,h.incidence_silent _ i z' d y hy',
    sub_zero]

end Room
end Gauge
end Critical.Shield.Method.Vary
