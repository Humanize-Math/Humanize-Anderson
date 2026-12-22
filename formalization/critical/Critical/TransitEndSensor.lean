import Critical.TransitFreezeRules
import Critical.MeterPhysicalRule

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Trajectory (Sensors compact_stateBox velocities)
open Trajectory.Chart (moveCost)
variable {n : ℕ} {w : Input}

def EndSensors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (b : Sensors State) : Sensors State where
  ι := b.ι ⊕ (ℝ × Gauge W φ m B (max N (n:ℝ)) × (Fourier → ℝ))
  X := Sum.elim b.X (fun _ => ℝ)
  metric := fun i => match i with
    | .inl j => b.metric j
    | .inr _ => inferInstanceAs (PseudoMetricSpace ℝ)
  read := fun i => match i with
    | .inl j => b.read j
    | .inr ⟨_,g,f⟩ => g.still (max N (n:ℝ)) f
  use := Sum.elim b.use (fun p => {w |
    (4/3)*N ≤ p.1 ∧ N < (n:ℝ)+1 ∧
    Site W φ m B J R N p.1 n w ∧ Controlled (max N (n:ℝ)) p.2.2})
  rate := Sum.elim b.rate (fun _ => C * Real.exp (-5*max α 0*max N (n:ℝ)))
  allowed := b.allowed
  convex := b.convex

def EndDirections (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C α : ℝ) (n : ℕ)
    (w : Input) (d : State) : Prop :=
  ∀ {L : ℝ}, (4/3)*N ≤ L → N < (n:ℝ)+1 →
    Site W φ m B J R N L n w → ∀ g : Gauge W φ m B (max N (n:ℝ)),
    ∀ f, Controlled (max N (n:ℝ)) f →
      LocalRay (g.still (max N (n:ℝ)) f) w (direction d) (C * Real.exp (-5*max α 0*max N (n:ℝ)))

theorem end_good {d : State} {b : Sensors State} :
    d ∈ (EndSensors W φ m B J R N C α n b).good w ↔
    d ∈ b.good w ∧ EndDirections W φ m B J R N C α n w d := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2 (.inl i) hi⟩,
      fun {L} hL hn hs g f hf => h.2 (.inr ⟨L,g,f⟩) ⟨hL,hn,hs,hf⟩⟩
  rintro ⟨hb,h⟩
  refine ⟨hb.1,?_⟩
  rintro (i|⟨L,g,f⟩) hi
  · exact hb.2 i hi
  exact h hi.1 hi.2.1 hi.2.2.1 g f hi.2.2.2

def observeEnd (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C α : ℝ) (r : Rules) : Rules :=
  { r with
    domain := fun _ n => stateBox n
    tests := fun N n => EndSensors W φ m B J R N C α n (r.tests N n) }

theorem SharedSites.end_outside (he : SharedSites W φ m B J R N)
    (hw : ¬ActiveCenter W φ m B J R N n w)
    (hr : ∀ u, (¬ (N < (n:ℝ)+1 ∧ ∃ L, Site W φ m B J R N L n u)) →
      (0:State) ∈ (r.tests N n).good u) :
    ∀ᶠ u in 𝓝[stateBox n] w, (0:State) ∈
      ((observe W φ m.half B J R (observeEnd W φ m B J R C α r)).tests N n).good u := by
  have hv : ∀ᶠ u in 𝓝[stateBox n] w, ¬ (N < (n:ℝ)+1 ∧ ∃ L, Site W φ m B J R N L n u) := by
    by_cases hn : N < (n:ℝ)+1
    · have h' : ¬NearSite W φ m B J R N n w := fun hu => hw ⟨hn,hu⟩
      exact (not_frequently.mp h').mono fun _ h h₀ => h h₀.2
    exact .of_forall fun _ h => hn h.1
  filter_upwards [hv] with u hu
  refine views_good.mpr ⟨end_good.mpr ⟨hr _ hu,?_⟩,?_⟩
  · intro L hL hn hs
    exact (hu ⟨hn,L,hs⟩).elim
  intro L A g hh ha _ hs
  have ht := Nat.lt_floor_add_one A
  rw [hh] at ht
  exact (hu ⟨ha.trans_lt ht,2*N,he hs⟩).elim


namespace Gauge
variable {δ : ℝ} {a : State}

variable (W φ m B J R) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c)

def endInstrument (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    {K δ c : ℝ} (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C α : ℝ) : Rules :=
  observe W φ m.half B J R (observeEnd W φ m B J R C α
    (physicalRule W φ m B J R hk hd hc))

theorem end_physical_tests (C α : ℝ) :
    ∀ᶠ N in atTop, PhysicalTests W φ m B J R N
      (observe W φ m B J R (endInstrument W φ m B J R hk hd hc C α)) := by
  filter_upwards [rooms W φ m B J R] with N h
  refine ⟨fun _ => Set.Subset.rfl,?_⟩
  intro n L A g w hn hl ha ht hs p hh a hv _
  have hx : a ∈ Allowed W φ m B J R N c n w :=
    sensor_good.mp (end_good.mp (views_good.mp (views_good.mp hv).1).1).1
  exact hx g hn hl ha ht hs (h g hn hl w ha.le hs) p hh

variable {W φ m B J R}

theorem end_outside (C α : ℝ) (hn : 0 < N) (he : SharedSites W φ m B J R N)
    (hw : ¬ActiveCenter W φ m B J R N n w) :
    let r := endInstrument W φ m B J R hk hd hc C α
    ∃ a ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      a ∈ (r.tests N n).good u := by
  intro r
  refine ⟨0,?_,he.end_outside (C:=C) (α:=α) (r:=physicalRule W φ m B J R hk hd hc) hw ?_⟩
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
