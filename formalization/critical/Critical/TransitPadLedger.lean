import Critical.TransitPadStubs
import Critical.TransitMomentLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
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



variable {f n : ℕ} {len : ℕ → ℕ}
local notation "rad" => Tangent.Radii.radius N A θ

def Padded (d : Board s w N θ M) (n : ℕ) (J R C : ℝ) (x : TangentV) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  |2*g*v.2.1 - leading w.2.1*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) →
  ∀ k (hk : k ≤ endIndex), Real.exp (-A/88) ≤ rad k → rad k ≤ Real.exp (-A/90) →
    d.charge hk x ≤ 4*(1+C)*Real.exp (-6*A/25) → d.Runs hk x J R n

def PadLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.LocalPasses h hg hq a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.Padded n J R C x



theorem to_flight (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (h₁ : 1 ≤ C) (ht : Reserve s C f len) {k : ℕ} (hk : k ≤ endIndex)
    (hl : Real.exp (-A/88) ≤ rad k) (hm : rad k ≤ Real.exp (-A/90))
    (hp : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hu : FlightRates W φ m B J R N C)
    (he : SlopeReady W φ m B J R N C d.small)
    (hb : d.PadLedger h hg hq n J R) : d.FlightLedger h hg hq n J R f len := by
  intro a b hf hc hF hG
  let e := d.price d.cumulant d.fourth
  obtain ⟨hv,hy'⟩ := hu d hp hy hg
  have hh := he s d.room hp hy h d.fit hg hq e a b hf hc (hy' a b hc hf.slope)
  obtain ⟨hp',hh'⟩ := hb a b hf hc hF hG
  refine ⟨hp',?_⟩
  have hi := Passes.iteration h hg hq h₁ (fun X => d.valid_mean X 0 (Nat.zero_le _)) hv hp'.passes
  have hd := (leading_le hp.2.2 (by linarith only [d.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2.trans h₁
  intro ρ x p F h₀' h₁' h₂' hv₀ hv₁ hv₂
  have hz := (s.vanish d.fit d.small d.room e x).mpr ⟨h₀',h₁',h₂'⟩
  have hD := Shooting.pad_charge h d.fit hg hq hd hf hh hi ρ hk hl hz
  change (d.price d.cumulant d.fourth).D k x ≤ _ at hD
  rw [d.price_at _ _ hk] at hD
  exact d.stubs h hk hm hD rfl ht (hh' ρ h₀' h₁' h₂' hv₀ hv₁ hv₂ k hk hl hm hD)

end Board
end Gauge
end Critical.Shield.Method.Vary
