import Critical.TangentThermalGauge
import Critical.TangentThirdTests

/-! Physical one- and three-slot prices on every annulus. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdProjectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference

/-- This uses the same physical projection of the two opposite frequencies
as the mass and kinetic rows. The tensor removes all ten quadratic terms. -/
def meanField (i : ℕ) :=
  (s.scheduled d.fit d.small (min_le_right i endIndex)).pairedSymbol (h₀) d.room (r₀)

def fourth (i : ℕ) (X : TangentV) :=
  Fourth.Thermal.limit (Fourth.Thermal.cut i (rad i ^ 2)) (rad i ^ 2) (d.meanField i X)

def physicalReadings := s.measurements d.fit d.small d.room (d.price d.cumulant d.fourth)

theorem reading_fourth (i : ℕ) (X : TangentV) :
    d.physicalReadings.F i X = Fourth.Thermal.limit (Fourth.Thermal.cut i (rad i ^ 2)) (rad i ^ 2) (d.meanField i X) := by
  change (if i = 0 then Shot.firstFourth
    ((s.scheduled d.fit d.small (Nat.zero_le _)).pairedSymbol (h₀) d.room (r₀)) (r₀)
    else d.fourth i) X = _
  by_cases hi : i = 0
  · subst i
    simp only [if_pos rfl,if_true,meanField,min_eq_left (Nat.zero_le _),Fourth.Thermal.cut,
      Fourth.Thermal.limit_zero]
    rfl
  · rw [if_neg hi]
    rfl

theorem reading_cumulant (i : ℕ) (X : TangentV) :
    d.physicalReadings.U i X = (s.table d.fit d.small d.room i).cost ν₀ (rad i ^ 2) X := rfl

theorem reading_charge (i : ℕ) (hi : i ≤ endIndex) (X : TangentV) :
    d.physicalReadings.D i X = d.charge hi X := congrFun (d.price_at _ _ hi) X

theorem reading_mass (i : ℕ) (hi : i ≤ endIndex) (X : TangentV) :
    d.physicalReadings.m i X = rad i ^ 2 * d.meanField i X 0 := by
  rw [physicalReadings,s.measure_mass d.fit d.small d.room _ hi]
  unfold meanField
  simp only [min_eq_left hi,Shot.pairedSymbol_apply,Fourth.even_zero]

theorem reading_matrix (i : ℕ) (hi : i ≤ endIndex) (X : TangentV) :
    d.physicalReadings.z i X = Tangent.Match.project (d.meanField i X) := by
  rw [physicalReadings,s.measure_matrix d.fit d.small d.room _ hi]
  unfold meanField
  simp only [min_eq_left hi,Shot.pairedSymbol_apply,Fourth.even_project]

def ProjectedLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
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

def CubicFourierTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
          (Gauge.Board.create p hu hw hr he).ProjectedLedger h hg hq n J R





theorem CubicFourierTests.cumulant {hu : β ≤ 1/100000000}
    (ht : CubicFourierTests W φ m B J R N C θ M hu) :
    CumulantTests W φ m B J R N C θ M hu := by
  intro n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  obtain ⟨E,he,hE⟩ := ht n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  refine ⟨E,he,?_⟩
  intro hgrid
  exact ⟨(Gauge.Board.create p hu hr hgrid he).fourth,hE hgrid⟩

end Critical.Shield.Method.Vary


