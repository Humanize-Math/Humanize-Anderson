import Critical.TangentThermalBarrier
import Critical.TangentThermalPanel
import Critical.TangentThermalBudget
import Critical.TangentFlowSpacePairSpeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalVeilInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source


variable {i l : ℕ} {x : UnitTorus}

def Strip (i l : ℕ) : Prop :=
  ∀ k, i ≤ k → k < l → s.grid.t l ≤ A^1*s.grid.t (k+1)

def saved (l : ℕ) := A^2*Real.sqrt (s.grid.t l)

variable {h} {z : ℕ → Ω}

theorem saved_quiet (hf : Strip (s:=s) i l) (hx : h.Quiet l 1 x z) {k : ℕ}
    (hi : i ≤ k) (hk : k < l) :
    ∀ y, dist y x ≤ saved (s:=s) l+Real.sqrt (s.grid.t (k+1))/10 → h.mask k z y = 0 :=
  hx k hk (hf k hi hk)

/-- A silent region removes every recent potential increment exactly. -/
theorem saved_field (hil : i ≤ l) (hf : Strip (s:=s) i l) (hx : h.Quiet l 1 x z)
    {f : UnitTorusDomain} (hu : Screen.Supported f (testing (saved (s:=s) l) x)) :
    ((h.stage l).V (restore W z) - (h.stage i).V (restore W z)) (f:H) = 0 := by
  have he (k : ℕ) (hi : i ≤ k) (hk : k ≤ l) :
      s.potentialAt k w z (f:H) = s.potentialAt i w z (f:H) := by
    induction k, hi using Nat.le_induction with
    | base => rfl
    | succ k hi ih =>
      have hr := quiet_insert s k (h.mask k z) hu (saved_quiet hf hx hi hk)
      rw [h.evolve,ContinuousLinearMap.add_apply,hr,add_zero]
      exact ih (by omega)
  rw [← h.potential,← h.potential,ContinuousLinearMap.sub_apply,he l hil le_rfl,sub_self]

theorem saved_jet (hil : i ≤ l) (hf : Strip (s:=s) i l)
    (U : ℕ → (ℕ → Ω) → Op) (c : ℝ) (v : Input)
    (ha : ∀ k, i ≤ k → k < l → h.AlignedJets (U k) (U (k+1)) c k v) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe l → ∀ x : UnitTorus, h.Quiet l 1 x z →
      ∀ f : UnitTorusDomain, Screen.Supported f (testing (saved (s:=s) l) x) →
        (h.correctedJet (U l) c l v z - h.correctedJet (U i) c i v z) (f:H) = 0 := by
  have h₀ : ∀ᵐ z ∂ν₀, ∀ k, i ≤ k → k < l → z ∈ h.safe (k+1) →
      h.correctedJet (U (k+1)) c (k+1) v z - h.correctedJet (U k) c k v z =
        s.update k (h.pulse (U k) c k v z) := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hi => ae_all_iff.mpr fun hk => ?_
    exact ha k hi hk
  filter_upwards [h₀] with z hz
  intro hl x hx f hu
  have he (k : ℕ) (hi : i ≤ k) (hk : k ≤ l) :
      h.correctedJet (U k) c k v z (f:H) = h.correctedJet (U i) c i v z (f:H) := by
    induction k, hi using Nat.le_induction with
    | base => rfl
    | succ k hi ih =>
      have hr := h.quiet_rate k z v (h.correctedJet (U k) c k v z) hu
        (saved_quiet hf hx hi hk)
      have hd := hz k hi hk (Shot.later_safe h hk hl)
      rw [eq_add_of_sub_eq hd,ContinuousLinearMap.add_apply]
      change s.update k (h.maskRate k z v _) (f:H) + _ = _
      rw [hr,zero_add]
      exact ih (by omega)
  rw [ContinuousLinearMap.sub_apply,he l hil le_rfl,sub_self]

end Room
end Gauge
end Critical.Shield.Method.Vary
