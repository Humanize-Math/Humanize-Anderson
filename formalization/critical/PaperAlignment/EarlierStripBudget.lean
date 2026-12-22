import PaperAlignment.EarlierStripCut
import PaperAlignment.EarlierFaceFloor
import Critical.AnnulusFreeRareRecall

/-! Control of the cut representation in the zero direction and under larger error allowances. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripBudgetUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {δ : ℝ} {e : s.Shot y} {X : TangentV} {g : TrueRule q} {p : PT} {z : ℕ → Ω}


variable {d} in
theorem StripCutAt.mono {hi : i ≤ endIndex} {hδ : 0 < δ}
    (h : d.StripCutAt hi e X g f hδ p z R)
    (hR : R ≤ L) : d.StripCutAt hi e X g f hδ p z L := by
  obtain ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hc,h⟩ := h
  exact ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hc,h.trans hR⟩

variable {d} in
theorem StripCutAt.zero {hi : i ≤ endIndex} {hδ : 0 < δ}
    (h : d.StripCutAt hi e X g f hδ p z R)
    (hc : d.current hi hi X z = 0) (hL : 0 ≤ L) : d.StripCutAt hi e X g f hδ p z L := by
  obtain ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hv,h⟩ := h
  refine ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hv,?_⟩
  rw [d.old_pair]
  simpa only [d.strip_row,hc,Reading.shortReport,physicalHeatSmoothedKernel,
    ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero,integral_zero,sub_zero,norm_zero] using hL

theorem strip_scale {H K₂ : ℝ} (hA : 0 < A) (hH : 0 ≤ A^6*H) :
    ‖A^6*H‖ * Real.exp (-(K₂+6)*A) ≤ Real.exp (-K₂*A)*H := by
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right hH (pow_pos hA 6)
  have he : A^6 ≤ Real.exp (6*A) := by
    simpa using (pow_le_pow_left₀ hA.le (show A ≤ Real.exp A by
      linarith only [Real.add_one_le_exp A]) 6).trans_eq (Real.exp_nat_mul A 6).symm
  rw [Real.norm_of_nonneg hH,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hh
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

theorem strip_sum_cost {H K₂ E F : ℝ} (ha : 10 ≤ A)
    (h₁ : E * H ≤ Real.exp (-(K₂+8)*A))
    (h₂ : F * H ≤ Real.exp (-(K₂+8)*A)) :
    (E+F)*H ≤ Real.exp (-(K₂+6+1)*A) := by
  rw [add_mul]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  have h : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

#print axioms StripCutAt.mono
#print axioms StripCutAt.zero
end Board
end Gauge
end Critical.Shield.Method.Vary
end