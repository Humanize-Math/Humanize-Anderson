import PaperAlignment.DampedPoint
import PaperAlignment.CommonEndpointSensors

/-! Compact domain and the global kinetic speed of the damped field.
The closure includes both insertion faces. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointDomainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
open Trajectory (Sensors)
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


def dampedDomain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) : Set Input :=
  closure {u | ∃ L, Site W φ m B J R N L n u}

theorem dampedDomain_box :
    dampedDomain W φ m B J R N n ⊆ stateBox n :=
  closure_minimal (by rintro u ⟨_,h⟩; exact h.range) (Trajectory.compact_stateBox n).isClosed

theorem dampedDomain_compact (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) :
    IsCompact (dampedDomain W φ m B J R N n) :=
  (Trajectory.compact_stateBox n).of_isClosed_subset isClosed_closure dampedDomain_box

theorem Site.damped (h : Site W φ m B J R N L n w) : w ∈ dampedDomain W φ m B J R N n :=
  subset_closure (show w ∈ {u | ∃ L, Site W φ m B J R N L n u} from ⟨L,h⟩)

theorem dampedDomain_near (h : w ∈ dampedDomain W φ m B J R N n) :
    NearSite W φ m B J R N n w := by
  intro hn
  obtain ⟨u,hu,hh⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (eventually_nhdsWithin_iff.mp hn)).exists
  obtain ⟨L,hs⟩ := hu
  exact hh hs.range ⟨L,hs⟩

def dampedRules (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C : ℝ) (r : Rules) : Rules where
  K := max r.K (184*(1+|C|)*64)
  δ := 1/400
  c := r.c
  size := r.size.trans (le_max_left _ _)
  power := by norm_num
  rate := r.rate
  tests := r.tests
  domain := dampedDomain W φ m B J R

open Lifts (MatrixData)
open Tangent Tangent.Match Tangent.Radii
theorem Shooting.Decays.speed {g d : ℝ} {T : Readings MatrixData} {x : State}
    (h : Shooting.Decays N A θ C g d T x)
    (hn : 0 < N) (hg : g^2*N ≤ 64) (hk : 184*(1+|C|)*64 ≤ K) :
    x ∈ velocities kinetic (moveCost K N (1/400)) := by
  obtain ⟨a,b,ρ,_,_,_,_,_,hh,_⟩ := h
  change ‖-kinetic x‖ ≤ _ at hh
  rw [norm_neg] at hh
  change ‖kinetic x‖ ≤ K*N^(-(2*(1/400:ℝ)))/N
  rw [show -(2*(1/400:ℝ)) = -1/200 by norm_num]
  apply hh.trans
  rw [le_div_iff₀ hn]
  calc
    _ = (184*(1+C)*(g^2*N))*N^(-1/200:ℝ) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul (by linarith only [le_abs_self C] : 184*(1+C) ≤ 184*(1+|C|))
        hg (by positivity) (by positivity)).trans hk

end Critical.Shield.Method.Vary
