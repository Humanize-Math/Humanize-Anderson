import Critical.TangentThirdUniform
import Critical.AnnulusHeatTests

/-! Initial three-channel estimate on the actual annular transport. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

/-- All three variations use precisely the same projected samples as the
variance. Only the subsequent propagation is left in the iteration. -/
def cumulant :=
  (s.thirdBlock d.fit d.small d.room (d.bills 0 0)).U

def CumulantLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) : Prop :=
  ∃ (F : ℕ → TangentV → ℝ),
    let e := d.price d.cumulant F
    let g := w.2.1.2.1
    let T := s.measurements d.fit d.small d.room e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry d.fit hg hq
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.later n J R C x


end Board
end Gauge

open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

def CumulantTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
          ∀ hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M),
          (Gauge.Board.create p hu hw hr he).CumulantLedger h hg hq n J R




theorem CumulantTests.annulus (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {R θ M : ℝ},
      Gauge.StrongSafe W φ m B J R N → CumulantTests W φ m B J R N C θ M hu →
      AnnulusTests W φ m B J R N C θ M hu := by
  filter_upwards [Gauge.Shot.third_uniform_initial W φ m hprof B J hu hc] with N hf
  intro R θ M hs ht n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  obtain ⟨E,he,hE⟩ := ht n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  obtain ⟨hstart,hfail⟩ := hs s hr hp hy p
  have hh := hf hr p hp hstart hfail
  refine ⟨E,he,?_⟩
  intro hgrid
  let d := Gauge.Board.create p hu hr hgrid he
  obtain ⟨F,hF⟩ := hE hgrid
  refine ⟨d.cumulant,F,?_⟩
  dsimp only
  intro a b hm hm' hx' ht'
  refine ⟨?_,hF a b hm hm' hx' ht'⟩
  refine s.table_initial p hu hr (d.bills 0 0) hg ?_
  simp only [Gauge.table,min_eq_left (Nat.zero_le _)]
  exact hh a b hm' hm.slope

end Critical.Shield.Method.Vary
