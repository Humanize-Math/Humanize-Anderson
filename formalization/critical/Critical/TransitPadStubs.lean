import Critical.TransitPadRun
import Critical.TransitPadCharge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadStubsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {k f n : ℕ} {len : ℕ → ℕ} {X : TangentV}
local notation "rad" => Tangent.Radii.radius N A θ

/-- Only geometric and scalar requirements. These hold uniformly on all the
grids in the comparison. -/
structure Reserve (s : Gauge W φ m B A) (C : ℝ) (f : ℕ) (len : ℕ → ℕ) : Prop where
  primary : Receives s A f (len 0)
  first : ∀ t : Gauge W φ m.half B A, Receives t A f (len 1)
  second : ∀ t : Gauge W φ m.half.half B A, Receives t A f (len 2)
  absorb : ∀ D, D ≤ 4*(1+C)*Real.exp (-6*A/25) →
      Real.exp (A/8)*D + Real.exp (-A/7) ≤ Real.exp (-A/9)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem reserve_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) (f : ℕ) (len : ℕ → ℕ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, Reserve s C f len := by
  filter_upwards [
    pad_previous (W:=W) (φ:=φ) (m:=m) (B:=B) (f+2+2*(4*len 0)),
    pad_previous (W:=W) (φ:=φ) (m:=m.half) (B:=B) (f+2+2*(4*len 1)),
    pad_previous (W:=W) (φ:=φ) (m:=m.half.half) (B:=B) (f+2+2*(4*len 2)),
    Shooting.pad_absorb C] with A h₀' h₁' h₂' hu s
  exact ⟨fun p => h₀' p,fun t {_} p => h₁' (s:=t) p,fun t {_} p => h₂' (s:=t) p,hu⟩

/-- A common physical motion, initialized at one index of the original
board, is used on all three grids. -/
structure Runs (d : Board s w N θ M) (hk : k ≤ endIndex) (X : TangentV)
    (J R : ℝ) (n : ℕ) : Prop where
  main : d.RunTo hk X s R
  first : NearSite W φ m.half B J R A n w → ∀ t : Gauge W φ m.half B A, d.RunTo hk X t R
  second : NearSite W φ m.half.half B J R A n w → ∀ t : Gauge W φ m.half.half B A, d.RunTo hk X t R

theorem stubs (hr : Regime C N θ) (hk : k ≤ endIndex)
    (hu : rad k ≤ Real.exp (-A/90))
    (hc : d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25))
    (hx : X.1 = 1) (ht : Reserve s C f len)
    (hd : d.Runs hk X J R n) :
    s.Stubs w (reverseVelocity (r₀) w.2.1.2.1 X) N J R n f len := by
  have hh := ht.absorb _ hc
  have hb : 2*β ≤ Critical.Budget.a := by unfold Critical.Budget.a; linarith only [d.small]
  have hy : ∀ L ∈ Icc A (2*N), -Critical.Budget.a*A ≤ -β*L := by
    intro L hL
    linarith only [mul_le_mul_of_nonneg_right hb s.pos.le,
      mul_le_mul_of_nonneg_left hL.2 q.beta.le,mul_le_mul_of_nonneg_left d.fit.low q.beta.le]
  have hy' : -Critical.Budget.a*A ≤ -N/100 := by
    unfold Critical.Budget.a
    linarith only [d.fit.low]
  have hm {y : ℝ} (p : s.Shot y) := d.early_of_run hr hk (pad_prefix s s le_rfl rfl rfl)
    hu hh hx ht.primary hd.main d.room p
  refine ⟨fun L hL p => hm p (hy L hL),fun p => hm p hy',?_,?_⟩
  · intro hn t hw L hL p
    have hl : -Critical.Budget.a*A ≤ -(β/2)*L := by
      linarith only [mul_le_mul_of_nonneg_right hb s.pos.le,
        mul_le_mul_of_nonneg_left hL.2 q.beta.le,mul_pos q.beta s.pos]
    exact d.early_of_run hr hk (pad_prefix s t (by linarith only [q.beta]) rfl rfl)
      hu hh hx (ht.first t) (hd.first hn t) hw p hl
  intro hn t hw L hL p
  have hl : -Critical.Budget.a*A ≤ -(β/2/2)*L := by
    linarith only [mul_le_mul_of_nonneg_right hb s.pos.le,
      mul_le_mul_of_nonneg_left hL.2 q.beta.le,mul_pos q.beta s.pos]
  exact d.early_of_run hr hk (pad_prefix s t (by linarith only [q.beta]) rfl rfl)
    hu hh hx (ht.second t) (hd.second hn t) hw p hl

end Board
end Gauge
end Critical.Shield.Method.Vary
