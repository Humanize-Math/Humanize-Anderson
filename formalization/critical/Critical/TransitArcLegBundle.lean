import Critical.TransitArcLegRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance legBundleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance legBundleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legBundleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise

open Tangent.Cylindrical.Local


open LinearFlow.Meter Shield.Alarm.OffBall
attribute [local instance] dual


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {x : State}
  {a L₀ a₀ : Coordinates.Kinetic} {t ξ σ κ C D₀ : ℝ} {Y : (ℕ → Ω) → Operator}
  {p : Seed.Cover (Real.sqrt t)} {hr : 0 < t/512}



structure TwinBundle (s : Gauge W φ m B A) (j : ℕ) (x : State)
    (t : ℝ) (a L : Coordinates.Kinetic) (Y : (ℕ → Ω) → Operator) (N ξ σ κ : ℝ) where
  Γ : Type
  I : Type
  [meas : MeasurableSpace Γ]
  home : s.Room (-A,x,0)
  d : home.RawMotion j Γ I
  a₀ : Coordinates.Kinetic
  hx : ‖a₀‖ ≤ 1/8
  p : Seed.Cover (Real.sqrt t)
  ht : 0 < t/512
  C : ℝ
  D : ℝ
  pos : 0 ≤ C
  width : 0 < D
  size : C ≤ legLimit ξ N
  range : D ≤ legLimit ξ N
  initial : ∀ ha : ‖a‖ ≤ 1/8, TwinColumn s j x p ht hx ha L N C D κ
  plain : ∀ u ∈ Ioo (0:ℝ) 1, ∀ hv : ‖line a u‖ ≤ 1/8,
    TwinColumn s j x p ht hx hv (-a) N C D κ
  response : TwinMotion d p ht a Y σ C D κ

def SourceWindow (s : Gauge W φ m B A) : Prop :=
  1 ≤ A ∧ ∀ {x : State} (h : s.Room (-A,x,0)) (j : ℕ), j ≤ s.grid.k →
    (motionBudget s:ℝ)*‖h.combined (coord (j+1)) j‖ ≤ (β/2)^2 * Shot.speed m A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem source_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, SourceWindow s := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*φ.radius),
    coord_small (W:=W) (B:=B) φ m] with A ha hb h
  intro s
  refine ⟨ha,?_⟩
  intro x r j hj
  refine h r ?_ _ j hj
  have he : r.data.i.ε = Real.exp (-(-(-A))) := record_scale r.pos x
  rw [he,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  linarith only [ha,hb,Real.add_one_le_exp A]

attribute [local instance] TwinBundle.meas

theorem TwinBundle.kernels (h : TwinBundle s j x t a L₀ Y N ξ σ κ)
    (hw : SourceWindow s) (hj : j ≤ s.grid.k)
    (ha : LinearFlow.Meter.Safe (s.gridPhase j x) t a K) (q₀ : KernelReader W Y)
    (hk : 0 < κ) (hf : FlatWindow κ ξ N) :
    Nonempty (Shot.KernelTests s (s.gridPhase j x) t a L₀ Y N ξ σ) :=
  h.home.twin_tests hj h.d hw.1 (hw.2 h.home _ hj) ha h.hx q₀ hk hf
    h.pos h.width h.size h.range (h.initial ha.origin.small)
    (fun u hv => h.plain u hv _) h.response

end Room
end Gauge
end Critical.Shield.Method.Vary
