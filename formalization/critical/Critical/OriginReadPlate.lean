import Critical.OriginReadSquare
import Critical.OriginReadBound
import Critical.OriginJetSample

/-! Initial centered square error on each admissible moving plate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orReadPlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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



open TwoLoop.Return
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def ReadCost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (p : Fit N A θ), w ∈ Plate β J A →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-β*A)) →
    let P₀ := s.scheduled p hu (Nat.zero_le _)
    let X := P₀.centeredMode hw.self_of_nhds
    let ℓ := stretch N A θ (-w.1)
    ∀ (hQ : matrixCube (G w.2.1) (1/8)) (a b : ℝ),
      let Y := centeredField (Seed.copy W 0) φ hQ (Real.exp (-(-w.1))) ℓ w.2.1.1 w.2.1.2.1 a b
      SquareBound (ν₀) (fun z => (X z:ℂ)-Y 0 z)
        (root N*(w.2.1.2.1*ℓ^2)^4/16)

theorem read_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ReadCost W φ m B J N hu := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (Room.read_square W φ m hprof B (2*|J|) q.beta (by positivity))
  filter_upwards [eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B))]
    with N hn hx hx' hj hf
  intro A θ s w hw p hp ha r X ℓ hQ a b Y
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let j := s.grid.firstFace (Real.log σ)
  let v := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hg,hg',-⟩ := h.plate_strength hp p
  obtain ⟨hl,hh,-⟩ := h.plate_physical hp p hx hx' hj hf ht
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have he := h₀ A (hn.trans p.low) h hp.1 hg hg' hi r.arc ha hm hl hh p.positive.le p.high
  have hi' : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hσ : v.S = (Real.exp (-(-w.1))*ℓ)^2 := by
    rw [ht]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hv : v.a = matrixHeat (G w.2.1) hQ := by
    have hz : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
    exact (show matrixHeat h.data.G h.cube = matrixHeat (G w.2.1) hQ by congr 1)
  have hg₀ := h.data.g_positive
  have hc : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have ha₀ : h.data.c = w.2.1.1 := (values h.pos w.2.1 h.inside).1
  have hα : Outer.amplitudeSq h.data.i v.S h.data.g = (h.data.g*ℓ^2)^2 := by
    rw [Outer.amplitudeSq,hi',hσ]
    field_simp
    ring
  have hbase := zero_lt_one.trans p.positive
  have hh' : 0 < root N := Real.rpow_pos_of_pos hbase _
  have hpos : 0 ≤ root N*(h.data.g*ℓ^2)^4/16 := by positivity
  have hi₀ := Tangent.Origin.read_bound (a:=a) (b:=b) (c:=h.data.c) (P:=Seed.product P)
    (Seed.copy W 0) φ h.data.i v hQ hv hi' hσ.symm hg₀
    (div_nonneg q.setup.bound s.startTime_pos.le) (fun z => h.bounded r.bound (restore W z))
    hpos (by rw [hα,← pow_mul] at he; exact he)
  rw [hc,ha₀] at hi₀
  exact hi₀

end Gauge
end Critical.Shield.Method.Vary
