import Critical.TransitWideSites

/-! Insert both observation clocks in the physical rule. At points
outside the active set neither clock creates a new constraint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideRulesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem GateSight.rays (h : GateSight W φ m B J R N r) (hn : 0 < N) :
    GateRays W φ m B J R N r := by
  intro n A g he ha w hw hs
  have h₀ : max N (n:ℝ) ≤ A := max_le ha (he ▸ Nat.floor_le g.pos.le)
  exact h n g he ha w hw hs.top N (by linarith only [hn])
    ⟨hs.range,h₀.trans hw,hs.top,mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num),
      hs.close,hs.gauge⟩

theorem both_sights (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C α : ℝ) (r : Rules) :
    let a := observeBoth W φ m B J R r
    let v := observe W φ m B J R (observe W φ m.half B J R (observeEnd W φ m B J R C α a))
    ∀ᶠ N in atTop, GateSight W φ m B J R N v ∧ GateSight W φ m.half B J R N v := by
  intro a v
  filter_upwards [wide_sight W φ m B J R,wide_sight W φ m.half B J R] with N h h'
  constructor
  · refine h v (fun _ => Set.Subset.rfl) ?_
    intro n w d hd
    exact (wide_good.mp (end_good.mp (views_good.mp (views_good.mp hd).1).1).1).2
  refine h' v (fun _ => Set.Subset.rfl) ?_
  intro n w d hd
  exact (wide_good.mp (wide_good.mp (end_good.mp (views_good.mp (views_good.mp hd).1).1).1).1).2

namespace Gauge
variable {δ : ℝ} {a : State}

variable (W φ m B J R) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c)

def wideInstrument (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    {K δ c : ℝ} (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (C α : ℝ) : Rules :=
  observe W φ m.half B J R (observeEnd W φ m B J R C α
    (observeBoth W φ m B J R (physicalRule W φ m B J R hk hd hc)))

theorem wide_physical_tests (C α : ℝ) :
    ∀ᶠ N in atTop, PhysicalTests W φ m B J R N
      (observe W φ m B J R (wideInstrument W φ m B J R hk hd hc C α)) := by
  filter_upwards [rooms W φ m B J R] with N h
  refine ⟨fun _ => Set.Subset.rfl,?_⟩
  intro n L A g w hn hl ha ht hs p hh a hv _
  have hx : a ∈ Allowed W φ m B J R N c n w :=
    sensor_good.mp (wide_good.mp (wide_good.mp (end_good.mp
      (views_good.mp (views_good.mp hv).1).1).1).1).1
  exact hx g hn hl ha ht hs (h g hn hl w ha.le hs) p hh

variable {W φ m B J R}

theorem wide_outside (C α : ℝ) (hn : 0 < N) (he : SharedSites W φ m B J R N)
    (hs : WideSites W φ m B J R N) (hw : ¬ActiveCenter W φ m B J R N n w) :
    let r := wideInstrument W φ m B J R hk hd hc C α
    ∃ a ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      a ∈ (r.tests N n).good u := by
  intro r
  refine ⟨0,?_,he.end_outside (C:=C) (α:=α) (r:=observeBoth W φ m B J R (physicalRule W φ m B J R hk hd hc)) hw ?_⟩
  · change ‖kinetic (0:State)‖ ≤ moveCost K N δ
    have hK : 0 < K := by linarith only [hk]
    rw [map_zero,norm_zero,moveCost]
    positivity
  intro u hu
  refine wide_good.mpr ⟨wide_good.mpr ⟨sensor_good.mpr ?_,?_⟩,?_⟩
  · intro L A g _ hl ha ht h'
    exact (hu ⟨(hl.trans_lt ha).trans ht,L,h'⟩).elim
  · intro L A g he ha _ ht hl hp
    have hh := Nat.lt_floor_add_one A
    rw [he] at hh
    exact (hu ⟨ha.trans_lt hh,2*N,hs ht hl (Or.inr hp)⟩).elim
  intro L A g he ha _ ht hl hp
  have hh := Nat.lt_floor_add_one A
  rw [he] at hh
  exact (hu ⟨ha.trans_lt hh,2*N,hs ht hl (Or.inl hp)⟩).elim

end Gauge
end Critical.Shield.Method.Vary
