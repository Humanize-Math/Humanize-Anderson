import Critical.SpatialCrop
import Critical.ShortBlock
import Critical.TransitSparseBall

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseBlurFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseBlurProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


open ShortTest.ShortAt

private theorem product_norm (u v : UnitTorusL2) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂ν) ≤ ‖u‖*‖v‖ := by
  have hp : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := ν)
    Real.HolderConjugate.two_two (f := u) (g := v)
    (hp.symm ▸ Lp.memLp u) (hp.symm ▸ Lp.memLp v)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,complexL2_integral_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] using hh

def localSlice (u : UnitTorusL2) (d : ℝ) (x : UnitTorus) :=
  cellProject (Metric.ball x d) measurableSet_ball u

theorem pulse_slice {d : ℝ} (ht : 0 < τ) (hn : 0 < n) (hd : Real.sqrt τ ≤ d)
    (u : UnitTorusL2) :
    ∀ᵐ x ∂ν, ‖Sync.heat ht hn u x‖ ≤
      ‖physicalHeatVector (div_pos ht (sq_pos_of_pos hn)) x‖*‖localSlice u d x‖ := by
  let hσ := div_pos ht (sq_pos_of_pos hn)
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable (τ/n^2) (χ_measurable τ)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le _ (χ_range τ) z).trans (hu.choose_spec.2 z)) u
  unfold Sync.heat Screen.CutHeat.operator
  filter_upwards [he] with x hx
  rw [hx,boundedIntegralKernelFn]
  let g := physicalHeatVector hσ x
  let f := localSlice u d x
  refine le_trans (norm_integral_le_of_norm_le
    ((Lp.memLp g).norm.integrable_mul (Lp.memLp f).norm) ?_) (product_norm g f)
  filter_upwards [cellProject_ae (Metric.ball x d) measurableSet_ball u,
    eventuallyEq_physicalHeatVector hσ x] with y hy hv
  change _ ≤ ‖g y‖ * ‖f y‖
  by_cases ha : y ∈ Metric.ball x d
  · rw [norm_mul,show g y = _ from hv,show f y = _ from hy,Set.indicator_of_mem ha]
    exact mul_le_mul_of_nonneg_right (Screen.CutHeat.kernel_norm_le _ (χ_range τ) _) (norm_nonneg _)
  have hc : Real.sqrt τ/10 ≤ dist x y := by
    rw [dist_comm]
    have := not_lt.mp (mt Metric.mem_ball.mpr ha)
    linarith only [this,hd,Real.sqrt_nonneg τ]
  rw [Screen.CutHeat.kernel,χ_outer ht x y hc,Complex.ofReal_zero,zero_mul,zero_mul,norm_zero]
  positivity

theorem RMS.slice {d T : ℝ} (h : RMS u d (T^2)) (hT : 0 ≤ T) (x : UnitTorus) :
    ‖localSlice u d x‖ ≤ d^2*T := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← complexL2_integral_norm_sq, mul_pow,← pow_mul]
  have hi := h x
  rw [← integral_indicator measurableSet_ball] at hi
  refine le_trans (le_of_eq ?_) hi
  apply integral_congr_ae
  filter_upwards [cellProject_ae (Metric.ball x d) measurableSet_ball u] with y hy
  rw [localSlice,hy]
  by_cases h : y ∈ Metric.ball x d <;> simp [h]

def smoothing := exists_physicalHeatVector_norm_le_inverse.choose
theorem smoothing_nn : 0 ≤ smoothing := exists_physicalHeatVector_norm_le_inverse.choose_spec.1

theorem RMS.blurred {d T : ℝ} (h : RMS u d (T^2)) (hT : 0 ≤ T)
    (ht : 0 < τ) (hn : 0 < n) (hs : τ/n^2 ≤ 1) (hd : Real.sqrt τ ≤ d)
    (hd' : d ≤ 8*Real.sqrt τ) : ∀ᵐ y ∂ν,
    ‖Sync.heat ht hn u y‖ ≤ 64*smoothing*n^2*T := by
  filter_upwards [pulse_slice ht hn hd u] with y hy
  refine hy.trans ((mul_le_mul (exists_physicalHeatVector_norm_le_inverse.choose_spec.2
    (div_pos ht (sq_pos_of_pos hn)) hs y) (h.slice hT y) (norm_nonneg _)
    (mul_nonneg smoothing_nn (by positivity))).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hd) hd' 2) hT)
    (mul_nonneg smoothing_nn (by positivity))).trans_eq ?_
  rw [mul_pow (8:ℝ),Real.sq_sqrt ht.le]
  unfold smoothing
  field_simp
  ring

end Critical.Shield.Spatial
