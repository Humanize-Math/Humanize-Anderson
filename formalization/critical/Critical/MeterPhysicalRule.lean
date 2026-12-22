import Critical.MeterPhysicalConvex

/-! Base velocity rule at fixed costs. The scalar, terminal and damped
readings are added by the existing observation constructions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseRuleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 85000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



open Trajectory (Sensors velocities activeStrip)

def physicalSensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R c N : ℝ) (n : ℕ) :
    Sensors State where
  ι := Empty
  X := fun _ => ℝ
  metric := fun _ => inferInstanceAs (PseudoMetricSpace ℝ)
  read := fun _ _ => 0
  use := fun _ => ∅
  rate := fun _ => 0
  allowed := Allowed W φ m B J R N c n
  convex := allowed_convex W φ m B J R N c n

def physicalRule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    {K δ c : ℝ} (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) : Rules where
  K := K
  δ := δ
  c := c
  size := hk
  power := hd
  rate := hc
  tests := physicalSensors W φ m B J R c
  domain := fun _ => stateBox

variable {δ C α : ℝ} {a : State} {n : ℕ}

theorem sensor_good :
    a ∈ (physicalSensors W φ m B J R c N n).good w ↔
      a ∈ Allowed W φ m B J R N c n w :=
  ⟨fun h => h.1,fun h => ⟨h,fun i => nomatch i⟩⟩

variable (W φ m B J R) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c)

def instrument (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    {K δ c : ℝ} (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C α : ℝ) : Rules :=
  observe W φ m.half B J R (observeTests W φ m B J R C α
    (physicalRule W φ m B J R hk hd hc))

theorem physical_tests (C α : ℝ) :
    ∀ᶠ N in atTop, PhysicalTests W φ m B J R N
      (observe W φ m B J R (instrument W φ m B J R hk hd hc C α)) := by
  filter_upwards [rooms W φ m B J R] with N h
  refine ⟨fun _ => Set.Subset.rfl,?_⟩
  intro n L A g w hn hl ha ht hs p hh a hv _
  have hx : a ∈ Allowed W φ m B J R N c n w :=
    sensor_good.mp (tests_good.mp (views_good.mp (views_good.mp hv).1).1).1
  exact hx g hn hl ha ht hs (h g hn hl w ha.le hs) p hh

variable {W φ m B J R}

theorem instrument_outside (C α : ℝ) (hn : 0 < N) (he : SharedSites W φ m B J R N)
    (hw : ¬ActiveCenter W φ m B J R N n w) :
    let r := instrument W φ m B J R hk hd hc C α
    ∃ a ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      a ∈ (r.tests N n).good u := by
  intro r
  refine ⟨0,?_,he.outside (C:=C) (α:=α) (r:=physicalRule W φ m B J R hk hd hc) hw ?_⟩
  · change ‖kinetic (0:State)‖ ≤ moveCost K N δ
    have hK : 0 < K := by linarith only [hk]
    rw [map_zero,norm_zero,moveCost]
    positivity
  intro u hu
  refine sensor_good.mpr ?_
  intro L A g _ hl ha ht hs
  exact (hu ⟨(hl.trans_lt ha).trans ht,L,hs⟩).elim

end Gauge
end Critical.Shield.Method.Vary
