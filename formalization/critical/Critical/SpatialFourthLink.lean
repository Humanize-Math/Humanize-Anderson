import Critical.SpatialFourthComponents
import Critical.SpatialFourthRestrictedBlock
import Critical.SpatialFourthSolve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthLinkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ q₀ : ℝ} {h}

def rangeFactor (_s : Gauge W φ m B A) := m.C*(⌊A⌋₊:ℝ)+4

def diameterAt (s : Gauge W φ m B A) (j : ℕ) := s.grid.t (j+1)

def feasible (h : s.Room w) (z : ℕ → Ω) (q₀ : ℝ) :=
  Spatial.Gate.zone (fun l => h.frozenMask l z) (diameterAt s) (rangeFactor s) q₀

theorem feasible_meas (n : ℕ) :
    MeasurableSet (h.feasible z q₀ n j) :=
  (zone_closed _ _ _ _ _ _).measurableSet

theorem Panel.close_link (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (n : ℕ)
    (hq : τ ≤ q₀ * (σ₀)) (hρ : 0 ≤ ρ) (hQ : Crowded s j i Q ρ) :
    restricted (h.feasible z q₀ (n+1) j) (h.fed z i j Q)/τ ≤
      blockFactor s C*ρ*(restricted (h.feasible z q₀ n i) Q/(σ₀)) +
        2*responseGain m*(priceAt s i * ‖Q‖ * F)/τ := by
  let V := {x : UnitTorus | h.frozenMask j z x ≠ 0}
  have hv : MeasurableSet V := ((h.frozenMask j z).continuous.measurable
    (measurableSet_singleton (0:ℝ))).compl
  have hh : MeasurableSet (h.feasible z q₀ (n+1) j) := feasible_meas _
  have hx : ∀ x ∉ V, h.fed z i j Q x = 0 := fun x hx =>
    h.frozen_inactive _ _ _ _ _ (not_not.mp hx)
  rw [restricted_active hh hv _ hx]
  refine p.restricted_block hp hi Q (hh.inter hv) ?_ hρ hQ
  intro x hx y hy
  have hz := hx.1
  unfold feasible at hz
  rw [zone,Set.mem_setOf] at hz
  refine hz hx.2 i hi hq y ?_
  have hi' : r₀ ≤ r₁ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj)
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  change dist y x ≤ (range₀)+(r₁)+2*(r₀) at hy
  change dist y x < (m.C*(⌊A⌋₊:ℝ)+4)*(r₁)
  linarith only [hi',ht,hy]

end Room
end Gauge
end Critical.Shield.Method.Vary
