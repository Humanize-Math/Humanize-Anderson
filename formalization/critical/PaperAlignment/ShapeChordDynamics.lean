import PaperAlignment.ShapeChordRegion
import PaperAlignment.ShapeChordFirst

/-! The dynamic derivative from all prior positive updates, for any signed insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {p : s.Shot y} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (s.grid.firstFace y)
local notation "Op" => UnitTorusOperator

local notation "X₀" => allowance β A
local notation "k₀" => s.grid.firstFace y
variable {Y : ℝ} {D : (ℕ → Ω) → Op} {v : Input}


theorem ChordZone.chord_weight (d : p.ChordZone h σ) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖D z‖) (X₀*Y)) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.chordEarlier (k₀) v D z‖) (4*X₀^2*Y) := by
  have hx := zero_le_one.trans r.big
  have hs := (c₀).positive
  have hk' : Major (ν₁) (E₀) 256 (fun z => (c₀).S*max (‖v.2.1.2.2‖*s.reserve) ‖D z‖) (X₀*Y+X₀*Y) := by
    refine ((Major.fixed (by decide : 0 < 256) (mul_nonneg hx hy)).add hk).mono le_rfl
      (.of_forall fun z => ?_)
    rw [mul_max_of_nonneg _ _ hs.le]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg hx hy))
    rw [mul_left_comm,mul_comm ‖_‖]
    exact (mul_le_mul (r.reserve.trans r.budget) hv (norm_nonneg _) hx).trans
      (le_add_of_nonneg_right (by positivity))
  refine (hk'.scale (by positivity : 0 ≤ 2*X₀)).mono (le_of_eq (by ring)) ?_
  refine .of_forall fun z => ?_
  refine (mul_le_mul_of_nonneg_left (h.chord_speed_extra p.bound v z D) hs.le).trans ?_
  have hd : 0 ≤ max (‖v.2.1.2.2‖*s.reserve) ‖D z‖ := (norm_nonneg _).trans (le_max_right _ _)
  rw [mul_left_comm (c₀).S]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.speed (by norm_num))
    (mul_nonneg hs.le hd)

theorem ChordZone.chord_test (d : p.ChordZone h σ) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖D z‖) (X₀*Y)) :
    Start.Test (ν₁) (E₀) (c₀) (h.chordEarlier (k₀) v D) (1/A*Y) := by
  have hc := zero_le_one.trans r.regular.big
  have hx := zero_le_one.trans r.big
  have hu := pow_nonneg (inv_nonneg.mpr hx) 3
  intro x x'
  refine ((d.support v D).paid hu hc hu (d.chord_weight r hy hv hk) r.actual
    r.regular x x').less ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right r.derivative hy)

end Critical.Shield.Method.Vary.Gauge.Shot
end