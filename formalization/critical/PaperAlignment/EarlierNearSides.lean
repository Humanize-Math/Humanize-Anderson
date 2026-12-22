import PaperAlignment.EarlierNearClose
import PaperAlignment.EarlierNearPointwise

/-! A majorant for the difference obtained as a sum of two one-sample costs. -/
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

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}


open FreeSum
theorem earlier_motion_pair (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e E γ K₀)
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 4 ≤ m₀)
    (hn : m₀/2*obsR + motionWindow M N θ * rad j ≤ R)
    (hp : m₀/2*obsR + m.padding φ (h₀).data.i s.grid (obs) ≤ R)
    :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2) ∧
      ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E →
        ‖d.motionReport e j X u z.1 - d.motionReport e j X u z.2‖ ≤ U z.1 + U z.2 := by
  have hm' : 0 ≤ m₀ := by linarith only [hm]
  have hu' : motionGap γ K₀ A (m₀/2) ≤ κ*(m₀/2/2) := by
    rw [motion_gap_eq hγ]
    refine le_trans (min_le_left _ _) ?_
    linarith only [mul_le_mul_of_nonneg_right hγ' hm',mul_nonneg hk.le hm']
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have hg' := mul_nonneg hg.le (Real.rpow_nonneg (by linarith only [hN] : 0 ≤ N) (2:ℝ))
  obtain ⟨U,hU,hU'⟩ := earlier_motion_sides (h:=h₀) (k:=obs) (a:=obsA) (by decide : 128 ≠ 0)
    hg' (Real.exp_pos _) hu hk hu' b (d.annularVelocity hj X) u (hb (Real.exp_pos _) b)
  rw [←d.motion_height_id hg]
  refine ⟨U,hU,?_⟩
  let hU₀ := (OffBall.rawInfo W (testing R u.1)).le
  have h₁ := (Twin.first ν₀ hU₀).quasiMeasurePreserving
  have h₂ := (Twin.second ν₀ hU₀).quasiMeasurePreserving
  have hi := d.earlier_gradient_boost e hg.le ha
  filter_upwards [h₁.ae (d.motion_entry e hj X),h₂.ae (d.motion_entry e hj X),
    h₁.ae hi,h₂.ae hi,d.earlier_gradient_remote e hg.le hN hk hγ hγ' ha ha' u hm' hp,
    d.earlier_velocity_inner b hj X h ht hl _ (by linarith only [hm] : 2 ≤ m₀/2) (Real.exp_pos _) hn]
      with z hq hr ha hb h' hi hs ht
  unfold motionReport
  rw [hq u,hr u]
  exact hU' z.1 z.2 (ha hs).2 (hb ht).2 (h' hs ht) hi

end Board
end Gauge
end Critical.Shield.Method.Vary