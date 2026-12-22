import PaperAlignment.EarlierShell

/-! Literal complex integral of the earlier heat kernel against the two recovered inputs. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator

def coeff (f g : H) (p : PT) : ℂ := star (f p.1) * g p.2

theorem coeff_int (f g : H) : Integrable (coeff f g) ν₂ := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  have hg := (Lp.memLp g).integrable (by norm_num)
  have hi : Integrable (fun x => star (f x)) μ₀ := by
    refine hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
    filter_upwards with x
    exact (norm_star _).le
  exact hi.mul_prod hg

theorem coeff_mul_int (f g : H) {K : PT → ℂ} (hK : Continuous K) :
    Integrable (fun p => coeff f g p * K p) ν₂ := by
  let F : C(PT,ℂ) := ⟨K,hK⟩
  have hC : ∀ p, ‖K p‖ ≤ ‖F‖ := fun p => F.norm_coe_le_norm p
  let C := ‖F‖
  refine ((coeff_int f g).norm.mul_const C).mono' ((coeff_int f g).aestronglyMeasurable.mul
    hK.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)

theorem coeff_kernel (ht : 0 < t) (T : Op) (f g : H) :
    let S := torusFourierHeat (L:=1) t ht.le
    ⟪S f,T (S g)⟫_ℂ = ∫ p, coeff f g p * physicalHeatSmoothedKernel ht T p ∂ν₂ := by
  intro S
  rw [torusFourierHeat_inner_symmetric,L2.inner_def,
    integral_prod _ (coeff_mul_int f g (continuous_physicalHeatSmoothedKernel ht T))]
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (T (S g))] with x hx
  rw [RCLike.inner_apply,hx,←ContinuousLinearMap.adjoint_inner_left,
    ←torusFourierHeat_inner_symmetric,L2.inner_def,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (T.adjoint (physicalHeatVector ht x))] with y hy
  rw [RCLike.inner_apply,hy,←inner_conj_symm,ContinuousLinearMap.adjoint_inner_left]
  unfold coeff physicalHeatSmoothedKernel
  simp only [starRingEnd_apply,star_star]
  ring

#print axioms coeff_kernel
end Gauge.Board
end Critical.Shield.Method.Vary