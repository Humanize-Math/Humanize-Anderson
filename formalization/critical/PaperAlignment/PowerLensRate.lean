import PaperAlignment.PowerLensExact
import PaperAlignment.PowerCrudeFreeFull
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ

open scoped ENNReal
open FreeSum
local notation "load₀" => d.physicalReadings
variable {g : ℝ}

open private free_loss_arith from PaperAlignment.PowerCrudeFreeRate
open private cover_both from PaperAlignment.PowerCrudeFreeFull

theorem weighted_high (hj : j < endIndex) (X : TangentV) (x : PT)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (hs₀ : 4 ≤ δ*N^θ)
    (hcost : View.columnMass*(4/β^2) ≤ A)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 96 ≤ A) (hB : 8*((2+1)+B+1)+2 ≤ A) :
    Bound ν₀ 256 (d.weightedShort hδ hj X x) (Real.exp ((historyExponent m+60)*A)*H) := by
  have hA := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hy
  let v := d.exactView hj hp
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let p := s.scheduled d.fit d.small hj.le
  have hs : Real.exp (-6*A) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb hB (by rw [record_length];linarith only [s.pos])
  have ht : Real.exp (-6*A) ≤ b.S :=
    hs.trans ((s.grid.first _ p.bound).trans (s.grid.onArc p.bound p.arc).before)
  have hb : 0 ≤ View.columnMass := sq_nonneg _
  have he := d.remaining_global hj hh hz
  let ℒ := d.exactLens hj hp hδ hu hs₀
  rw [d.weighted_eq hj hp hδ hu hs₀ X x]
  have hme : AEStronglyMeasurable (d.remainingKernel hj X) ν₀ :=
    (d.current_global_meas hj.le hj X).sub aestronglyMeasurable_const
  refine ((he.weighted (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hb) ?_).bound
    ((ℒ.touch x).continuous.comp_aestronglyMeasurable hme)).mono ?_
  · exact .of_forall fun z => (ℒ.touch_bound x _).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb (by norm_num)) (norm_nonneg _))
  exact free_loss_arith hb (by positivity) hy hn ht
    (hcost.trans (by linarith only [Real.add_one_le_exp A]))

theorem weighted_full (hj : j < endIndex) (X : TangentV) (x : PT)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (hs₀ : 4 ≤ δ*N^θ)
    (hcost : View.columnMass*(4/β^2) ≤ A)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 96 ≤ A) (hB : 8*((2+1)+B+1)+2 ≤ A)
    (he : d.good = (h₀).safe (level s N θ (endIndex)))
    (hra : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hl : 0 ≤ L) (hc : eLpNorm (d.weightedShort hδ hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal L) :
    Bound ν₀ 128 (d.weightedShort hδ hj X x) (L + Real.exp (-2*A)*H) := by
  have hi := d.weighted_high hj X x hδ hu hs₀ hcost hp hm hh hf hn hB
  have hg : d.good ⊆ (h₀).safe (level s N θ (j+1)) := by
    rcases (show j+1 ≤ endIndex from hj).eq_or_lt with h'|h'
    · rw [h',he]
    exact d.safe _ h'
  have hu : Bound (d.pointLaw (j+1)) 128 (d.weightedShort hδ hj X x) L :=
    ⟨hl,hi.measured.mono_measure Measure.restrict_le_self,by simpa using hc⟩
  refine cover_both d.measured (hu.mono_measure (Measure.restrict_mono hg le_rfl)) ?_
  refine (hi.short _ hra).mono (le_of_eq ?_)
  rw [mul_right_comm,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
end
