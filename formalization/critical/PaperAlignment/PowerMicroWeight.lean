import PaperAlignment.PowerMicroObservation
import Critical.AnnulusFrozenSlices

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Tangent.Even
open scoped ENNReal
local notation "ν" => (volume : Measure UnitTorus)

def vectorMass (f : UV) := (ν).withDensity (fun x => ENNReal.ofReal (‖f x‖^2))

theorem vector_norm (f : UV) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner f f)]
  apply integral_congr_ae
  filter_upwards with x
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (f x)

theorem vector_total (f : UV) : vectorMass f univ = ENNReal.ofReal (‖f‖^2) := by
  rw [vectorMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,vector_norm]
  exact (ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
    (.of_forall fun _ => sq_nonneg _)).symm

theorem vector_mul (f : UV) (q : C(UnitTorus,ℂ)) :
    (∫ x, ‖q x‖^2 ∂vectorMass f) = ‖torusMultiplication q f‖^2 := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖f x‖^2)) ν :=
    ((Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2).ennreal_ofReal
  rw [vectorMass,integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),vector_norm]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe q f] with x hx
  rw [hx,norm_mul,mul_pow,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem vectorBound {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {C : ℝ} {F : Y → C(UnitTorus,ℂ)} {n : ℕ} (hn : n ≠ 0) (hC : 0 ≤ C)
    (hm : StronglyMeasurable F)
    (hf : ∀ x : UnitTorus, Bound μ n (fun z => ‖F z x‖^2) C)
    (u : UV) :
    Bound μ n (fun z => ‖torusMultiplication (F z) u‖^2) (‖u‖^2*C) := by
  haveI : IsFiniteMeasure (vectorMass u) := ⟨by rw [vector_total]; exact ENNReal.ofReal_lt_top⟩
  let G (z : Y × UnitTorus) := ‖F z.1 z.2‖^2
  have hg : Measurable G := by
    have hh : Measurable (fun z : Y × UnitTorus => (F z.1,z.2)) :=
      (hm.measurable.comp measurable_fst).prodMk measurable_snd
    exact (continuous_eval.measurable.comp hh).norm.pow_const _
  have hh := Bound.set_average (ρ:=vectorMass u) (F:=G) hn hC
    (fun _ _ => hg.aestronglyMeasurable) hf univ
  simp only [Measure.restrict_univ,G,vector_mul,Measure.real,vector_total,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  exact hh
end Critical.Shield.Method.Vary.Gauge.Room
end
