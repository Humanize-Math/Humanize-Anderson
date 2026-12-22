import Critical.TransitArcStripRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripSampleArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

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

/-- The window and the slot are witnesses. Only the integer strip and
the input are used for sampling. -/
structure StripPoint (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V N : ℝ) where
  n : ℕ
  w : Input
  visit : ∃ M L a b, Visit W φ m B J V N M L n a b w

namespace StripPoint
variable (x y : StripPoint W φ m B J V N)

theorem sizes (hn : 6 ≤ N) : N/3 ≤ (x.n:ℝ) ∧ (x.n:ℝ) ≤ 4*N := by
  obtain ⟨_,_,_,_,h⟩ := x.visit
  exact h.scale_range hn

theorem overlap (ht : x.w.1 = y.w.1) :
    x.n = y.n ∨ (x.n+1 = y.n ∧ -x.w.1 = y.n) ∨ (y.n+1 = x.n ∧ -x.w.1 = x.n) := by
  obtain ⟨_,_,_,_,h⟩ := x.visit
  obtain ⟨_,_,_,_,h'⟩ := y.visit
  exact h.adjacent h' ht

end StripPoint

namespace StripRange
variable (h : StripRange W φ m B J γ N)

def station (n : ℕ) (hl : N/3 ≤ (n:ℝ)) (hu : (n:ℝ) ≤ 4*N) :=
  Classical.choice (h.sites hl hu)

def atPoint (x : StripPoint W φ m B J V N) : Station W φ m B γ N x.n :=
  h.station x.n (x.sizes h.large).1 (x.sizes h.large).2

def modes (x : StripPoint W φ m B J V N) := (h.atPoint x).modes x.w

def raw (x : StripPoint W φ m B J V N) := Meter.raw ν₀ N 0 (h.modes x)

def read (x : StripPoint W φ m B J V N) := Meter.scaleReading N (h.raw x)

theorem around (x : StripPoint W φ m B J V N) :
    ∀ᶠ u in 𝓝 x.w, (h.atPoint x).gauge.Room u := by
  obtain ⟨_,_,_,_,hv⟩ := x.visit
  exact h.room hv _

theorem anchor_invariant (x y : StripPoint W φ m B J V N)
    (hn : x.n = y.n) (ht : x.w.1 = y.w.1) (hx : x.w.2.1 = y.w.2.1) :
    h.modes x = h.modes y := by
  have ha := (h.around x).self_of_nhds
  have hb := (h.around y).self_of_nhds
  rcases x with ⟨n,⟨t,z,u⟩,h₁⟩
  rcases y with ⟨n',⟨t',z',v⟩,h₂⟩
  change n = n' at hn
  change t = t' at ht
  change z = z' at hx
  subst n' t' z'
  funext k ω
  unfold modes Station.modes
  rw [Shot.harmonic_eq _ _ ha,Shot.harmonic_eq _ _ hb]
  rfl

/-- Select a recorded sample, without using the incoming mass. -/
def representative (V M : ℝ) (x : State) (z : Fast) : Prop :=
  ∃ y : StripPoint W φ m B J V N, -y.w.1 = M ∧ y.w.2.1.2 = x.2 ∧ z = h.read y

def picked (V M : ℝ) (x : State) := Classical.epsilon (h.representative V M x)

theorem picked_eq (x : StripPoint W φ m B J V N) :
    ∃ y : StripPoint W φ m B J V N, x.w.1 = y.w.1 ∧ x.w.2.1.2 = y.w.2.1.2 ∧
      h.picked V (-x.w.1) (0,x.w.2.1.2) = h.read y := by
  have he : ∃ z, h.representative V (-x.w.1) (0,x.w.2.1.2) z :=
    ⟨h.read x,x,rfl,rfl,rfl⟩
  obtain ⟨y,ht,hy,hz⟩ := Classical.epsilon_spec he
  exact ⟨y,(neg_injective ht).symm,hy.symm,hz⟩

end StripRange
end Batch
end Critical.Shield.Method.Vary
