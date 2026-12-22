import Critical.TransitArcSwitchMoment
import Critical.TransitFlatIdentity
import Critical.MeterBoundaryProof

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

theorem Shot.rolling_law (p : s.Shot y) (hw : s.Room w)
    (hM : M = -w.1) (hl : A ≤ M)
    {a : c₀} (hs : Solution (s.rolling M w.2.1) (s.grid.firstFace y) y a) :
    Screen.Near a.a β ∧ ∀ k, IdentDistrib (p.harmonic k w)
      (switchModes a y k) ν₀ (supply P) := by
  subst M
  refine ⟨?_,fun k => p.harmonic_law hw hl hs k⟩
  rw [← s.fixed_rolling hl] at hs
  rw [hs.symbol]
  exact hw.near

theorem Shot.nominal_law {v : Gauge W φ m B M} (p : v.Shot y)
    (hw : v.Room (-M,x,0)) {a : c₀}
    (hs : Solution (v.sample x) (v.grid.firstFace y) y a) :
    ∀ k, IdentDistrib (p.harmonic k (-M,x,0)) (switchModes a y k) ν₀ (supply P) := by
  have hh : Solution (v.rolling M x) (v.grid.firstFace y) y a := by
    rwa [v.rolling_at_base]
  exact (p.rolling_law hw (neg_neg M).symm le_rfl hh).2

theorem Shot.sample_face (p : s.Shot y) (x : State) :
    Face (s.sample x) y (s.grid.firstFace y) := by
  rw [← s.rolling_at_base]
  exact ⟨p.bound,p.arc⟩

def SwitchCovered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) : Prop :=
  ∀ {M y : ℝ} {x : State}, M = (⌊A⌋₊:ℝ)+1 → y ≤ -β*M →
    Trajectory.Body.Safe β J M x → ∀ (s : Gauge W φ m B A) (v : Gauge W φ m B M),
    s.Shot y → v.Shot y → Through (v.sample x) P y R →
      Paid W (s.rolling M x) ⌊A⌋₊ (s.grid.firstFace y) ∧
      Paid W (v.sample x) ⌊(v.sample x).i.length⌋₊ (v.grid.firstFace y)

theorem switch_covered (hr : 40 ≤ R) (hu : 6*R ≤ L)
    (hv : ∀ᶠ M in atTop, Reset.Available W φ m B J L M) :
    ∀ᶠ A in atTop, SwitchCovered W φ m B J R A := by
  have hp : 0 < R := by linarith only [hr]
  obtain ⟨T,hT⟩ := eventually_atTop.mp hv
  filter_upwards [incoming_of_available hp hu hv,eventually_ge_atTop T]
    with A hi hA M y x he hy hx s v p p' hh
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  have hf : Face (s.rolling M x) y (s.grid.firstFace y) := ⟨p.bound,p.arc⟩
  have hf' := p'.sample_face x
  have hc := switch_prefix (g:=s) hi le_rfl he hx hy hr hh p.bound
  obtain ⟨d⟩ := Reset.select s he (fun l h => hT l (hA.trans h)) hx hy hf
    (.inl (hc.strict hp hu))
  have hs := (hT M (hA.trans hl)).reliable v hx
  exact ⟨d.paid_end p.bound,paid_record (v.valid hx) hf'.bound
    (hs.2 _ hf'.bound (hh.near hp hu hf').1)⟩

end Gauge
end Critical.Shield.Method.Vary
