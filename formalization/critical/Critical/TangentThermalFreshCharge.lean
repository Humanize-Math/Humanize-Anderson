import Critical.TangentThermalFreshSum
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFreshChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {D : ℕ}

theorem fresh_scale {σ : ℝ} (ha : 4 ≤ A) (hh : 0 ≤ H) (hσ : 0 < σ)
    (hu : σ ≤ Real.exp (13*A)*H) :
    σ * (A^(4*D+15)*(A^(r+13)*H/σ)+2*Real.exp (-(16:ℝ)*A)) ≤
      A^((4*D+15)+(r+13)+1)*H := by
  let Z := A^((4*D+15)+(r+13))*H
  have he : σ * (A^(4*D+15)*(A^(r+13)*H/σ)) = Z := by
    unfold Z
    rw [pow_add A (4*D+15) (r+13)]
    field_simp
    ring
  have hZ : H ≤ Z :=
    le_mul_of_one_le_left hh (one_le_pow₀ (by linarith))
  have hs : σ * Real.exp (-(16:ℝ)*A) ≤ H := by
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm,←Real.exp_add]
    exact mul_le_of_le_one_left hh (Real.exp_le_one_iff.mpr (by linarith))
  rw [mul_add,he,pow_succ,mul_right_comm _ A]
  change Z+_ ≤ Z*A
  linarith only [hs,hZ,hh,mul_le_mul_of_nonneg_left ha (hh.trans hZ)]

theorem charged_hits (hr : d.Retention) (hs : d.SafeCost) (hk : k ≤ endIndex)
    (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hc : d.Certified) (hm : |M| ≤ A) (hA : Price A D 16)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hd : ∀ l, i ≤ l → l < k → (load₀).D l X ≤ A^r * H)
    (x : UnitTorus) :
    Bound ν₀ 128 (fun z => scaling w A (r₀) X * d.hitSum hk X i D x z)
      (A^((4*D+15)+(r+13)+1)*H) := by
  have ha : 4 ≤ A := by linarith only [s.large]
  have hh := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hf := (balancing_norm s.pos.le hx).trans hv
  have hp : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  have he := d.hits_bound hk X i x hA hw hn hc
    (div_nonneg (mul_nonneg (pow_nonneg s.pos.le (r+13)) hh) hp.le)
    (fun l hl hl' t => (d.retained_row hr hs hk hl' hh hv hf t).mono
      (div_le_div_of_nonneg_right
        (segment_price hm ha d.fit.positive.le d.fit.low hh (hd l hl hl')) hp.le))
  have h := he.scale (scaling w A (r₀) X)
  rw [Real.norm_of_nonneg hp.le] at h
  exact h.mono (fresh_scale ha hh hp hf)

end Board
end Gauge
end Critical.Shield.Method.Vary
