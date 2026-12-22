import Critical.AnnulusReindex

/-! Spatially normalized white noise probes and disjoint spherical shells. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularSpatialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric
local notation "μ" => (volume : Measure UnitTorus)

def probeCell (s : Set UnitTorus) (h : MeasurableSet s) : RealTorusL2 :=
  indicatorConstLp 2 h (measure_ne_top μ s) (1:ℝ)

theorem probeCell_ae (s : Set UnitTorus) (h : MeasurableSet s) :
    ⇑(probeCell s h) =ᵐ[μ] s.indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

theorem probeCell_sq (s : Set UnitTorus) (h : MeasurableSet s) :
    ‖probeCell s h‖^2 = (μ).real s := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have hi : ∫ _ in s, (1:ℝ) ∂μ = (μ).real s := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [← hi,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [probeCell_ae s h] with z hz
  rw [hz]
  by_cases hs : z ∈ s <;> simp [hs]

def Supported (v : RealTorusL2) (s : Set UnitTorus) := ∀ᵐ z ∂μ, z ∉ s → v z = 0

theorem separate {v u : RealTorusL2} {s t : Set UnitTorus} (hv : Supported v s)
    (hu : Supported u t) (hd : Disjoint s t) : ⟪v,u⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hv,hu] with z hx hy
  by_cases hz : z ∈ s
  · rw [hy (disjoint_left.mp hd hz),inner_zero_right,Pi.zero_apply]
  · rw [hx hz,inner_zero_left,Pi.zero_apply]

def normalizedCell (s : Set UnitTorus) (h : MeasurableSet s) : RealTorusL2 :=
  ‖probeCell s h‖⁻¹ • probeCell s h

theorem cell_support (s : Set UnitTorus) (h : MeasurableSet s) {t : Set UnitTorus} (ht : s ⊆ t) :
    Supported (normalizedCell s h) t := by
  filter_upwards [probeCell_ae s h,Lp.coeFn_smul ‖probeCell s h‖⁻¹ (probeCell s h)] with z hz hv
  intro hn
  rw [normalizedCell,hv,Pi.smul_apply,hz,indicator_of_not_mem (mt (@ht z) hn),smul_zero]

theorem cell_one (s : Set UnitTorus) (h : MeasurableSet s) (hv : 0 < (μ).real s) :
    ‖normalizedCell s h‖ = 1 := by
  have hp : ‖probeCell s h‖ ≠ 0 := fun hh => by
    rw [← probeCell_sq s h,hh,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
    exact (lt_irrefl _) hv
  rw [normalizedCell,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hp]

end Critical.Tangent.Cylindrical.Local

