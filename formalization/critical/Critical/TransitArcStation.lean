import Critical.TransitArcSelection
import Critical.TransitArcIdentity
import Critical.TransitArcRooms
import Critical.TransitArcLowRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance portalArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

/-- The state and anchor belong to one subinterval of an integer strip. -/
structure Visit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V N M L : ℝ) (n : ℕ)
    (a b : ℝ) (w : Input) : Prop where
  low : N/2 ≤ M
  top : M ≤ L
  short : L ≤ 2*M
  high : L ≤ 4*N
  left : -L ≤ a
  right : b ≤ -M
  strict : a < b
  slot : Slot n a b
  time : w.1 ∈ Icc a b
  anchor : GateState W φ m B J V L (-a) w.2.2
  current : GateState W φ m B J V L (-w.1) w.2.1
  close : dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2

namespace Visit
variable (h : Visit W φ m B J V N M L n a b w)
include h

theorem lengths : N/2 ≤ -w.1 ∧ -w.1 ≤ 4*N ∧ (n:ℝ) ≤ -w.1 ∧ -w.1 ≤ (n:ℝ)+1 := by
  obtain ⟨hl,hu⟩ := h.slot.strip
  have ht := h.time
  constructor
  · linarith only [h.low,h.right,ht.2]
  exact ⟨by linarith only [h.high,h.left,ht.1],by linarith only [hu,ht.2],
    by linarith only [hl,ht.1]⟩

theorem scale_range (hn : 6 ≤ N) : N/3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*N := by
  obtain ⟨hl,hu,hl',hu'⟩ := h.lengths
  exact ⟨by linarith only [hl,hu',hn],hl'.trans hu⟩

theorem adjacent {n' : ℕ} {M' L' a' b' : ℝ} {w' : Input}
    (h' : Visit W φ m B J V N M' L' n' a' b' w') (he : w.1 = w'.1) :
    n = n' ∨ (n+1 = n' ∧ -w.1 = n') ∨ (n'+1 = n ∧ -w.1 = n) := by
  obtain ⟨_,_,hl,hu⟩ := h.lengths
  obtain ⟨_,_,hl',hu'⟩ := h'.lengths
  rcases lt_trichotomy n n' with hh|hh|hh
  · have hh' : (n:ℝ)+1 ≤ n' := by exact_mod_cast (show _ + 1 ≤ _ from hh)
    have hu'' : (n':ℝ) ≤ n+1 := by linarith only [hl',he,hu]
    have hc := le_antisymm hh' hu''
    exact Or.inr (Or.inl ⟨by exact_mod_cast hc,by linarith only [he,hl',hu,hc]⟩)
  · exact Or.inl hh
  have hh' : (n':ℝ)+1 ≤ n := by exact_mod_cast (show _ + 1 ≤ _ from hh)
  have hu'' : (n:ℝ) ≤ n'+1 := by linarith only [hl,he,hu']
  have hc := le_antisymm hh' hu''
  exact Or.inr (Or.inr ⟨by exact_mod_cast hc,by linarith only [he,hl,hu',hc]⟩)

end Visit

structure Station (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B γ N : ℝ) (n : ℕ) where
  gauge : Gauge W φ m.half B n
  shot : gauge.Shot (-γ*N)

namespace Station
variable (z : Station W φ m B γ N n)

def modes (w : Input) (k : Grid 4) := z.shot.harmonic k w

def raw (w : Input) := z.shot.rawStrip N w

def read (w : Input) := z.shot.stripReading N w

end Station

end Batch
end Critical.Shield.Method.Vary
