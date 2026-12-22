import PaperAlignment.CrudeCellsInput
import Critical.AnnulusFreeReceipt
import Critical.AnnulusBallZero
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance pcIdleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)

theorem idle_every_row (hk : k ≤ endIndex) (X : TangentV) (hv : forward (r₀) w.2.1.2.1 X = 0)
    {i : ℕ} (hi : i < k) (t : UnitTorus) : Bound ν₀ p ((d.walk X k i).read t) 0 := by
  rw [d.kept X hi]
  have hh := d.idle_row_charge (hi.trans_le hk) hv t
  have he := hh.upper
  rw [zero_div,ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he
  have he' := (eLpNorm_eq_zero_iff hh.measured
    (by norm_num : ((128:ℕ):ℝ≥0∞) ≠ 0)).mp he
  refine ⟨le_rfl,hh.measured,?_⟩
  simp only [eLpNorm_congr_ae he',eLpNorm_zero,ENNReal.ofReal_zero,le_refl]

theorem completeNoise_idle (hp : 0 < p) (hk : k ≤ endIndex) (X : TangentV)
    (hv : forward (r₀) w.2.1.2.1 X = 0) : Bound ν₀ (2*p) (d.completeNoise hk X) 0 := by
  let u := d.motion hk X
  let b := scan (d.walk X k) N θ k
  let c := scaling w A (r₀) X
  have he : Bound ν₀ (2*p) (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A p * 0) :=
    b.average_even W ((h₀).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) hp.ne' le_rfl
      (fun i t => d.idle_every_row hk X hv i.1.1.isLt (place i t))
  exact (he.scale c).mono (by rw [mul_zero,mul_zero])

theorem motion_cells_idle (hp : 0 < p) (X : TangentV)
    (hv : forward (r₀) w.2.1.2.1 X = 0) : d.MotionCells X (2*p) 0 := by
  intro i hi r b u
  have h := (d.completeNoise_idle (k:=i+1) hp hi X hv).sub
    (d.completeNoise_idle hp hi.le X hv) (by omega)
  have he := d.completeNoise_increment hi X
  have hh : Bound ν₀ (2*p) (fun z => ∫ t, d.stepDirection hi X z t) 0 :=
    (h.major (h.measured.congr he)
      (he.mono fun z hz => le_of_eq (congrArg norm hz.symm))).mono (by simp)
  exact hh.major ((Room.crudeCell b u).continuous.comp_aestronglyMeasurable hh.measured)
    (.of_forall fun _ => Room.crudeCell_norm b u _)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
