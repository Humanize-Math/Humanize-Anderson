import PaperAlignment.EarlierNearWidth
import PaperAlignment.EarlierNearPhysical
import PaperAlignment.EarlierNearSignal

/-! A common event for the motion estimates at every annular scale and all directions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection

theorem SensorSetup.earlier_gradient {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ θ : ℝ}, 0 < δ → 0 < θ → ∀ M : ℝ,
    ∃ κ > (0:ℝ), ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      d.room.self_of_nhds.data.i.ε * φ.radius ≤ Real.exp y →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        d.MotionGradient e (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) κ (x.2.1*N^δ) ∧
        ∀ (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
          ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  filter_upwards [SensorSetup.earlier_paid g hsc hB family hT hh hδ hβ hgauge,
    Room.joint_gradient g hB family hT hh hδ hβ] with R hp hg
  filter_upwards [hp,hg] with J hp hg
  intro δ θ hδ hθ M
  obtain ⟨κ,hk,hg⟩ := hg hδ
  refine ⟨κ,hk,?_⟩
  filter_upwards [hp hθ M,hg] with N hp hg
  refine ⟨hp.1,?_⟩
  intro A x s d hw hx hq hrun y e hy hi hφ
  let h := d.room.self_of_nhds
  obtain ⟨E,hE,hE',ha⟩ := hg d.fit.low d.fit.high h e hy hw hx hrun hφ
  refine ⟨E,hE,hE',?_,?_⟩
  · have hb := (ae_restrict_iff' (h.safe_meas e.bound)).mp
      (ha _ (Nat.lt_succ_of_le hi))
    filter_upwards [hb] with z hz hz'
    exact hz hz'.1 hz'.2
  intro X H hX j hj r hr b i
  exact hp.2 d hw hx hq hrun X hX hj hr b i

end Board
end Gauge
end Critical.Shield.Method.Vary