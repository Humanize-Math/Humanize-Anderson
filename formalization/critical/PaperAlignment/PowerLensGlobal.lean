import PaperAlignment.PowerLensPair
import PaperAlignment.PowerCrudeReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option Elab.async false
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
variable {δ : ℝ} (hδ : 0 < δ)

def shortRowEntry (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) (z : ℕ → Ω) : ℂ :=
  Reading.shortReport ((h₀).contact hj ht).positive hδ (d.runningRow hk X hj ht z) x

theorem shortRow_measured (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) :
    AEStronglyMeasurable (d.shortRowEntry hδ hk X hj ht x) ν₀ := by
  let a := (h₀).contact hj ht
  have hc : Continuous (fun T => Reading.shortReport a.positive hδ T x) := by
    unfold Reading.shortReport physicalHeatSmoothedKernel
    fun_prop
  exact hc.comp_aestronglyMeasurable (d.running_measured_global hk X hj ht)

def shortProbeConstant (δ : ℝ) :=
  (exists_physicalHeatVector_norm_le_inverse.choose/δ)^2

theorem short_report_norm {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) (hs : δ ≤ 1)
    (T : UnitTorusOperator) (x : PT) :
    ‖Reading.shortReport hu hδ T x‖ ≤ shortProbeConstant δ * ‖T‖ := by
  let c := exists_physicalHeatVector_norm_le_inverse.choose
  have hC : 0 ≤ c := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hp := mul_pos hδ hu
  have hh' : δ*u ≤ 1 := mul_le_one₀ hs hu.le hv
  have hh := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hp hh'
  rw [Reading.shortReport,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ u^3),
    physicalHeatSmoothedKernel]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul
    (hh x.1) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh x.2)
      (norm_nonneg _))) (norm_nonneg _) (mul_nonneg hC (by positivity)))) (by positivity : 0 ≤ u^3)).trans ?_
  exact le_trans (le_of_eq (b:=u*(shortProbeConstant δ*‖T‖)) (by
    unfold shortProbeConstant
    field_simp;ring)) (mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hv)

def shortRate (δ β : ℝ) := shortProbeConstant δ * ((4/β^2)*(8*(β+1)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem short_factor_bound (s : Gauge W φ m B A)
    (hr : Room.crudeReserve q B ≤ Real.exp A)
    (hc : 3*shortRate δ β ≤ Real.exp A)
    (hh : 0 ≤ H) (c : ℝ) :
    shortRate δ β*((s.reserve+2)*(Real.exp (c*A)*H)) ≤ Real.exp ((c+4)*A)*H := by
  have hp := q.beta
  have hn : 0 ≤ shortRate δ β := mul_nonneg (sq_nonneg _) (by positivity)
  have he : 1 ≤ Real.exp (3*A) := Real.one_le_exp_iff.mpr (by have := s.pos; positivity)
  have hu : s.reserve ≤ Real.exp (3*A) := by
    refine (Room.crude_reserve s).trans ((mul_le_mul_of_nonneg_right hr
      (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add]
    ring_nf
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show shortRate δ β*(s.reserve+2) ≤
      Real.exp A*Real.exp (3*A) from ?_) (by positivity : 0 ≤ Real.exp (c*A)*H)).trans_eq ?_
  · have hh' := mul_le_mul_of_nonneg_left
      (show s.reserve+2 ≤ 3*Real.exp (3*A) by linarith only [hu,he]) hn
    linarith only [hh',mul_le_mul_of_nonneg_right hc (Real.exp_pos (3*A)).le]
  · rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf

theorem short_row_all (hs₀ : δ ≤ 1) (h : d.Higher X p H c) (hp : p ≠ 0)
    (hr : Room.crudeReserve q B ≤ Real.exp A)
    (hc : 3*shortRate δ β ≤ Real.exp A)
    (hk : k ≤ endIndex) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j) (x : PT) :
    Bound ν₀ p (d.shortRowEntry hδ hk X hj ht x) (Real.exp ((c+4)*A)*H) := by
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.1) (Real.exp_pos _)
  have hf := short_factor_bound s hr hc hy c
  have hb := q.beta
  have hn : 0 ≤ shortRate δ β := mul_nonneg (sq_nonneg _) (by positivity)
  have hh := d.input_bound h hp hk hj
  let a := (h₀).contact hj ht
  let v := forward (r₀) w.2.1.2.1 X
  let D := fun z => (h₀).tangentJet j z v - d.U hk X j z
  have hu : a.S ≤ 1 := (h₀).observation_time hj ht
  have hs : s.startTime ≤ a.S := (s.grid.first j hj).trans (s.grid.onArc hj ht).before
  have ha := a.positive
  have h₀' := s.reserve_pos
  refine ((hh.weighted hn (.of_forall fun z => ?_)).bound
    (d.shortRow_measured hδ hk X hj ht x)).mono hf
  have hw := s.sandwich_size a z hu hs ((h₀).bounded hj (restore W z)) v.2.1 (D z)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ s.reserve*‖v.2.1‖ + ‖D z‖),
    shortRate,mul_assoc (shortProbeConstant δ)]
  exact (short_report_norm hδ ha hu hs₀ _ x).trans
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
