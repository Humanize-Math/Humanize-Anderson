import Critical.ClockFrozenFunction

/-! Identification of the true frozen observable on any retained incoming face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenContactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open LinearFlow

theorem frozen_data {Z : Type} [MeasurableSpace Z] (y : Contact Z β)
    (hx : ‖kinetic x‖ ≤ 1/8) (ha : y.a.ω = matrixSymbol (G x)) :
    Meter.Secure y.b (radiusTime (-y.s)) (kinetic x) (radiusTime (-y.s)/β) ∧
      Meter.Frame y.b (kinetic x) ∧
      Frozen.field y.b (-y.s) x = arcPotential y.a y.b (-y.s) := by
  have ht := Mass.pos (-y.s)
  have he : Meter.screen (radiusTime (-y.s)) (kinetic x) = y.a.L y.s := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [Meter.screen,Meter.harmonics_repr (Meter.shift_sum ht hx),
      RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,ha]
    rfl
  have hs : Meter.Secure y.b (radiusTime (-y.s)) (kinetic x) (radiusTime (-y.s)/β) := by
    refine ⟨ht,hx,div_pos ht y.pos,?_⟩
    intro z f
    rw [he,div_mul_eq_mul_div,le_div_iff₀ y.pos,mul_comm _ β]
    exact y.gap z f
  refine ⟨hs,?_,?_⟩
  · intro k
    have hh : y.a = matrixHeat (G x) (cube x hx) := by
      generalize y.a = a at ha ⊢
      cases a with
      | mk ω lower upper =>
        change ω = _ at ha
        subst ω
        rfl
    rw [y.principal,hh,Stay.D_wave]
    rfl
  · funext z
    have hr := (hs.solve z).1
    rw [he] at hr
    rw [Frozen.field,y.arc_field,hr.unique (y.inverse z)]
    rfl

def frozenSample (g : Gauge W φ m B A) (M : ℝ) (x : State) (t : ℝ) :=
  (g.rolling M x).pre (g.grid.firstFace t)

def frozenMatrix (g : Gauge W φ m B A) (N : ℝ) (w : Input) (b : State) :=
  Frozen.measuredMatrix (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) b

def frozenVar (g : Gauge W φ m B A) (N : ℝ) (w : Input) (b : State) :=
  Frozen.measuredVar (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) b

def frozenClock (g : Gauge W φ m B A) (N : ℝ) (w : Input) (b : State) :=
  Frozen.measuredClock (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) b

theorem frozen_scan (g : Gauge W φ m B A) (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1)
    (h₀ : g.grid.logPoint 0 ≤ t) (h₁ : t ≤ g.grid.logPoint g.grid.k) :
    let d := g.frozenSample M x t
    Meter.Secure d (radiusTime t) (kinetic x) (radiusTime t/β) ∧
      Meter.Frame d (kinetic x) ∧ Frozen.field d t x = g.scanField M x t := by
  obtain ⟨hi,ht⟩ := g.grid.first_spec h₀ h₁
  obtain ⟨y,ha,hb,hs⟩ := g.rolling_contact hx hl hu hi ht
  have hh : y.a.ω = matrixSymbol (G x) := by
    rw [ha]
    have h₀ : (g.rollingPoint M x).G = G x :=
      (values (g.pos.trans_le (le_max_left A M)) x (by rw [max_eq_right hl];exact hx.toInside : Inside (max A M) x)).2.2
    rw [← h₀]
    rfl
  have he := frozen_data y hx.matrix hh
  rw [ha,hb,hs] at he
  exact he

end Gauge
end Critical.Shield.Method.Vary
