import PaperAlignment.DecaySystem
import Critical.TransitTestedSolve
import Critical.TransitMomentLedger
import Critical.TransitMomentRoots
import Critical.TransitMomentRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance decayBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge.Board

theorem active_decay (d : Board s w N θ M)
    (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hC : C ≤ N) (h₁ : 1 ≤ C)
    (hK : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (hδ : δ ≤ 1/400)
    (hk : 184*(1+C)*64 ≤ K) (hr : c ≤ β/240)
    (hctrl : StubControl W φ m B J R N f len)
    (htrack : EndControl W φ m B J R N C α)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hp : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hi : FirstRoots W φ m B J R N C d.small)
    (hu : FlightRates W φ m B J R N C)
    (he : SlopeReady W φ m B J R N C d.small)
    (htp : ∀ X : Tangent.Match.Velocity MatrixData, X.1 = 1 →
      ‖direction (reverseVelocity (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      (s.endShot d.fit d.small).FixedTransport d.room.self_of_nhds (d.finalBlock.U X))
    (G : Trajectory.DirectionTest) (hl : d.TestedLedger G h hg hq n J R f len) :
    let r := wideInstrument W φ m B J R hK hd hc C α
    let T := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)
    ∃ v ∈ velocities kinetic (moveCost K N δ),
      Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1) T v ∧ ∀ᶠ u in 𝓝[stateBox n] w,
      v ∈ (((FieldSpeed.guard W φ m B J R C θ G).limitRule (observe W φ m B J R r)).tests N n).good u := by
  let e := d.price d.cumulant d.fourth
  obtain ⟨a,b,hf,hb,hx,hx'⟩ := hi s d.room hp hy h d.fit hg hq e
  obtain ⟨hv,hy'⟩ := hu d hp hy hg
  have hh := he s d.room hp hy h d.fit hg hq e a b hf hb (hy' a b hb hf.slope)
  obtain ⟨hl,hm⟩ := hl a b hf hb hx hx'
  have ht := Passes.iteration h hg hq h₁ (fun X => d.valid_mean X 0 (Nat.zero_le _)) hv hl.passes
  have hd' := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2.trans h₁
  have hlead := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).1
  refine Shooting.tested_decay h d.fit hg hq hd' hf hh ht hlead G hC hK hd hc hδ hk hr
    hctrl htrack hs hn ha d.room d.finalBlock (s.openBlock d.fit d.small d.room e)
    (congrArg Bounds.D (d.prices d.cumulant d.fourth).symm) htp ?_
  intro ρ x hh'
  obtain ⟨h₁',h₂',h₃'⟩ := (s.vanish d.fit d.small d.room e x).mp hh'
  exact hm ρ h₁' h₂' h₃'

end Gauge.Board

end Critical.Shield.Method.Vary
