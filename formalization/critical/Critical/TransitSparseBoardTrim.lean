import Critical.TransitSparseApply
import Critical.TransitSparseTrim
import Critical.PivotPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseBoardTrimFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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






variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ


/-- The measured marked columns and the local sensor are the only
observations still required after the shared early charge. -/
def MarkedTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R : ℝ) : Prop :=
  let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {y : ℝ} (p : t.Shot y),
    -Critical.Budget.a*A ≤ y → y ≤ -b*A →
    t.BeforeShot w y (2*R) → h.Exclusion (t.grid.firstFace y) (crudePrice r) →
    (∀ l < t.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*t.grid.logPoint (l+1)+1)) →
    ∀ g : t.Shot (Real.log (rad k)),
      Shot.Sparse.MarkedChecks p g h v (Shot.Sparse.velocity h v (d.follow h hk X))

structure MarkedRuns (d : Board s w N θ M) (hk : k ≤ endIndex) (X : TangentV)
    (J R : ℝ) (n : ℕ) : Prop where
  main : d.MarkedTo hk X s R
  first : NearSite W φ m.half B J R A n w → ∀ t : Gauge W φ m.half B A, d.MarkedTo hk X t R
  second : NearSite W φ m.half.half B J R A n w →
    ∀ t : Gauge W φ m.half.half B A, d.MarkedTo hk X t R

def MarkedHandoff (d : Board s w N θ M) (n : ℕ) (J R C : ℝ) (x : TangentV) : Prop :=
  let g := w.2.1.2.1
  let v := reverseVelocity (r₀) g x
  |2*g*v.2.1 - leading w.2.1*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) →
  ‖kinetic v‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) →
  ‖direction v‖ ≤ Real.exp (8*A) →
  ∀ k (hk : k ≤ endIndex), Real.exp (-A/88) ≤ rad k → rad k ≤ Real.exp (-A/90) →
    d.charge hk x ≤ 4*(1+C)*Real.exp (-6*A/25) → d.MarkedRuns hk x J R n

def MarkedLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.MixedPasses h hg hq a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.MarkedHandoff n J R C x

theorem MarkedTo.cells {d : Board s w N θ M} {hk : k ≤ endIndex}
    (hm : d.MarkedTo hk X t R) (hl : Real.exp (-A/88) ≤ rad k)
    (hp : w ∈ Plate b J A) (hr : Shot.Sparse.Settled W φ r B J R A) :
    d.CellsTo hk X t R := by
  intro hw h y p ha₀ h₁ hs he ha g
  have hx := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hl)).mpr hl
  have hu : -A/100 ≤ y := by unfold Critical.Budget.a at ha₀; linarith only [ha₀]
  exact hr p g h _ _ hp hu h₁ hx hs hw (hm hw h p ha₀ h₁ hs he ha g)

structure Triple (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) : Prop where
  main : Shot.Sparse.Settled W φ m B J R A
  first : Shot.Sparse.Settled W φ m.half B J R A
  second : Shot.Sparse.Settled W φ m.half.half B J R A

theorem marked_ledger (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hJ : 0 < J) (hn : ⌊A⌋₊ = n)
    (hp : w ∈ Plate β J A) (hr : Triple W φ m B J R A)
    (hm : d.MarkedLedger h hg hq n J R) : d.CellLedger h hg hq n J R := by
  have hl : max A (n:ℝ) = A := max_eq_left (by rw [← hn]; exact Nat.floor_le s.pos.le)
  intro x y he hc ha₀ h₁
  obtain ⟨hb,hk⟩ := hm x y he hc ha₀ h₁
  refine ⟨hb,?_⟩
  intro ρ z P F hF hP hv hv₁ hv₂ hv₃ k hk' h₁ h₂ h₃
  have hh := hk ρ hF hP hv hv₁ hv₂ hv₃ k hk' h₁ h₂ h₃
  refine ⟨hh.main.cells h₁ hp hr.main,?_,?_⟩
  · intro hn t
    have hu := hn.plate hJ s.pos
    rw [hl] at hu
    exact (hh.first hn t).cells h₁ hu hr.first
  intro hn t
  have hu := hn.plate hJ s.pos
  rw [hl] at hu
  exact (hh.second hn t).cells h₁ hu hr.second

end Board
end Gauge
end Critical.Shield.Method.Vary
