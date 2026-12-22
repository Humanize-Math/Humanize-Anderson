import Critical.TangentThermalRetained

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm



def KeptPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    d.SafeCost → d.Pulses → ∀ {J}, w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, d.KeptMoments X hj p.g H c F → d.DirectionMoments X hj p.g H c F

theorem kept_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh₀ : 100 ≤ m.H)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m + 2) :
    ∀ᶠ N in atTop, KeptPrices W φ m B N := by
  let c := 2*historyExponent m+60
  have hy := unit_128 W φ m B hp hh₀
  obtain ⟨γ,_,hx⟩ := marked_schedule W φ m B c
  filter_upwards [hy,hx,travelled W φ m B,
    Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (128*64*exists_physicalHeatVector_norm_le_inverse.choose/β))]
    with N hf hh htr hz
  intro A θ M C w s d hs ha J hp ht hg hq a b hu hv x j hj z p X H c' F h
  have hsc := hf d hs (by linarith only [s.pos,hp.1]) ht hg hq hu hv x hj.le
  have hH : 0 ≤ H := by
    refine d.request_pos p ?_ x X hj.le
    have hn := zero_lt_one.trans_le ht.ready.large
    change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
    positivity
  have hx' := hh s d.fit
  have hw : d.Travelled := htr d (by linarith only [s.pos,hp.1])
  have hb := hz.trans (Real.exp_le_exp.mpr d.fit.low)
  have he := KeptMoments.single h hs hp hx'.ready hw hsc hb hc hH
  exact single_to_direction he hs hp ha hx' hsc ht
    (le_trans (le_abs_self _) (matched_bounds ht hg hq hu hv d.fit.low).2.2) hH

end Board
end Gauge
end Critical.Shield.Method.Vary
