import PaperAlignment.EarlierRaw

/-! The envelope for the bare variation has at most polynomial moments. -/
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




def bareCost (q : Plan β) (A : ℝ) (i j : ℕ) :=
  4/β^2 * (8*(β+q.setup.potential*A^i+1) + A^(i+j+5))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem start_moment (hn : 0 < n)
    (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) (i j : ℕ) :
    Bound ν₀ n (fun z => startEnvelope s i j ‖(h₀).width z‖) (bareCost q A i j) := by
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  have ht := s.startTime_pos
  let c := 8*(β+q.setup.potential*A^i+1)
  have he : 0 ≤ c := by unfold c; positivity
  have h := ((Bound.constant (le_of_eq (Real.norm_of_nonneg he))).add
    (hy.norm.scale (A^(i+j)*s.startTime)) hn.ne').scale (4/β^2)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ A^(i+j)*s.startTime),
    Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2)] at h
  refine h.mono ?_
  unfold c bareCost
  rw [pow_add _ (i+j)]
  exact le_of_eq (by field_simp; ring)

theorem bare_entries (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (d.point e).S ≤ 1) (hS : (d.point e).S ≤ A^i*s.startTime)
    (hr : (1+allGain m K)^(s.grid.firstFace y) ≤ A^j) (X : TangentV) :
    let V := forward (r₀) w.2.1.2.1 X
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) →
      ∀ p : PT, ‖Reading.report (d.point e).positive
        (d.pointRow e (Nat.zero_le (endIndex)) X z) p‖ ≤ Reading.report_bound.choose *
          (startEnvelope s i j ‖(h₀).width z‖ * shortSize s V) := by
  intro V
  obtain ⟨hc,hh⟩ := Reading.report_bound.choose_spec
  filter_upwards [d.bare_operator e hg hp hu hS hr X] with z hz hs p
  exact (hh (d.point e).positive hu _ p).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (hz hs) hc))

#print axioms start_moment
#print axioms bare_entries
end Board
end Gauge
end Critical.Shield.Method.Vary