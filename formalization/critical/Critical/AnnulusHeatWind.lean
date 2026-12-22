import Critical.AnnulusHeatEvent

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularHeatWindFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

def price (U F : ℕ → TangentV → ℝ) :=
  s.windBlock d.fit d.small d.room (d.bills U F)

theorem price_at (U F : ℕ → TangentV → ℝ) {j : ℕ} (hj : j ≤ endIndex) :
    (d.price U F).D j = d.charge hj := d.charge_min hj

/-- Only the later physical propagation and the two half-grid comparisons
are left. Transport of the terminal inverse is supplied by the annulus. -/
def later (n : ℕ) (J R C : ℝ) (x : TangentV) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  let D := d.charge (le_refl (endIndex)) x
  |2*g*v.2.1 - leading w.2.1*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) → s.TailMean w v N R D ∧ s.TailHeat w v N R D ∧
  (NearSite W φ m.half B J R A n w → ∀ g : Gauge W φ m.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v A R D) ∧
  (NearSite W φ m.half.half B J R A n w → ∀ g : Gauge W φ m.half.half B A,
    (∀ᶠ u in 𝓝 w, g.Room u) → g.TailMean w v A R D)

open Tangent.Match

def Ledger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) : Prop :=
  ∃ (U F : ℕ → TangentV → ℝ),
    let e := d.price U F
    let g := w.2.1.2.1
    let T := s.measurements d.fit d.small d.room e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry d.fit hg hq
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      e.Cubic N g a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.later n J R C x

theorem ledger_wind (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (n : ℕ) (J R : ℝ)
    (ht : ∀ X : TangentV, X.1 = 1 →
      ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      (s.endShot d.fit d.small).FixedTransport (h₀) (d.finalBlock.U X))
    (hl : d.Ledger h hg hq n J R) :
    Shooting.WindEstimates h d.fit d.small w hg hq s d.room n J R := by
  obtain ⟨U,F,hh⟩ := hl
  refine ⟨d.bills U F,d.finalBlock,?_⟩
  rw [d.prices]
  intro e g D T α z a b hm ha hi he
  obtain ⟨hc,hi,hl⟩ := hh a b hm ha hi he
  refine ⟨hc,hi,?_⟩
  intro ρ x p G hG hP hp
  have hh : d.later n J R C x := hl ρ hG hP hp
  change Shooting.WideRequirement d.finalBlock n J R C D x ((d.price U F).D _ x)
  rw [d.price_at U F (le_refl _)]
  intro hv hk hn
  obtain ⟨hm,he,h₁,h₂⟩ := hh hv hk hn
  exact ⟨hm,he,h₁,h₂,ht x rfl hn⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
