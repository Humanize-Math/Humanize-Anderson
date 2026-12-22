import PaperAlignment.PowerLensRestart
import PaperAlignment.EarlierPreparation
import PaperAlignment.EarlierFocusedFar
import PaperAlignment.EarlierFocusedSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {δ H : ℝ} (hδ : 0 < δ)

theorem short_report_norm_time {u : ℝ} (hu : 0 < u) (hv : u ≤ 1) (hs : δ ≤ 1)
    (T : UnitTorusOperator) (x : PT) :
    ‖Reading.shortReport hu hδ T x‖ ≤ shortProbeConstant δ * (u * ‖T‖) := by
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
  exact le_of_eq (by unfold shortProbeConstant;field_simp;ring)

theorem short_initial {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (hu : δ ≤ 1) (hS : (d.point e).S ≤ 1)
    (h : d.BareObservation e D n Y)
    (X : TangentV) (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H) (p : PT)
    (hy : Bound ν₀ 128 Y (bareCost q A i j)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) 128
      (d.shortRowEntry hδ (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (4*shortProbeConstant δ*H*bareCost q A i j) := by
  have hc : 0 ≤ shortProbeConstant δ := sq_nonneg _
  have hH := (norm_nonneg _).trans hX
  have hf := hy.norm.scale (4*shortProbeConstant δ*H)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*shortProbeConstant δ*H)] at hf
  refine (hf.mono_measure Measure.restrict_le_self).major
    ((d.shortRow_measured hδ (Nat.zero_le (endIndex)) X e.bound e.arc p).mono_measure
      Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),ae_restrict_of_ae (h.2 X)] with z hz hv
  rw [shortRowEntry,d.runningRow_block,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  let V := forward (r₀) w.2.1.2.1 X
  have hV : shortSize s V ≤ 4*H := (short_basic s V).trans
    (mul_le_mul_of_nonneg_left hX (by norm_num))
  exact (short_report_norm_time hδ (d.point e).positive hS hu _ p).trans
    ((mul_le_mul_of_nonneg_left ((hv hz).1.trans (mul_le_mul (le_abs_self _)
      hV (shortSize_nn s V) (abs_nonneg _))) hc).trans_eq
      (by rw [Real.norm_eq_abs];ring))

theorem short_initial_price (q : Plan β) (δ : ℝ) (i j : ℕ) :
    ∀ᶠ A in atTop, 4*shortProbeConstant δ*bareCost q A i j + 1 ≤ A^(i+j+6) := by
  let L := 4/β^2 * (8*(β+q.setup.potential+1)+1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*shortProbeConstant δ*L+1)] with A ha hu
  let F := A^(i+j+5)
  have he : 1 ≤ F := one_le_pow₀ ha
  have hb := q.beta
  have hq := q.setup.bound
  have hi : A^i ≤ F := pow_le_pow_right₀ ha (by omega)
  have hm : bareCost q A i j ≤ L * F := by
    unfold bareCost L
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hi hq
    have h₂ := le_mul_of_one_le_right hb.le he
    change 8*(β+q.setup.potential*A^i+1)+F ≤ _
    linarith only [h₁,h₂,he]
  have hc : 0 ≤ shortProbeConstant δ := sq_nonneg _
  change _ ≤ A^((i+j+5)+1)
  rw [pow_succ']
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) he).trans
    ((le_of_eq (show 4*shortProbeConstant δ*(L*F)+F =
      (4*shortProbeConstant δ*L+1)*F by ring)).trans
        (mul_le_mul_of_nonneg_right hu (zero_le_one.trans he)))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
