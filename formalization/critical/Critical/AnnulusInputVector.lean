import Critical.AnnulusInputKernel
import Critical.SpatialInitial

/-! The continuous convolution rows represent the bridge vectors at
every point. This permits pointwise estimates even for a fixed center. -/
noncomputable section
namespace Critical.Decay.WarmLine
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Shield.Method.Vary.Gauge.Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ} (ht : 0 < t)

def corrRows : C(UnitTorus × UnitTorus, ℂ) :=
  ⟨fun p => conj (convolution G t p),Complex.continuous_conj.comp (continuous_convolution hG ht)⟩

def corrVector (x : UnitTorus) := torusInitialDataL2 ((corrRows hG ht).curry x)

theorem corrVector_continuous : Continuous (corrVector hG ht) :=
  (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ).continuous.comp
    (corrRows hG ht).curry.continuous

theorem corrVector_ae (x : UnitTorus) : ⇑(corrVector hG ht x) =ᵐ[(volume : Measure UnitTorus)]
    fun z => conj (convolution G t (x,z)) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) _ ((corrRows hG ht).curry x)

theorem corrVector_inner (f : UnitTorusL2) :
    (fun x => ⟪corrVector hG ht x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(boost (matrixHeat G hG) ht f) := by
  rw [operator_eq hG ht]
  apply Filter.EventuallyEq.trans _ (boundedIntegralKernelOperator_coe _ _ _ _).symm
  refine .of_forall fun x => ?_
  dsimp only [boundedIntegralKernelFn]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [corrVector_ae hG ht x] with z hz
  rw [hz,RCLike.inner_apply]
  change f z * conj (conj (convolution G t (x,z))) = _
  rw [starRingEnd_self_apply,mul_comm]

end Critical.Decay.WarmLine


namespace Critical.Shield.Spatial.Warm
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t δ γ w B : ℝ} {G : KineticMatrix}

open Method.Vary.Gauge.Shot
theorem boost_scalar :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w κ : ℝ} (hw : 0 < w), w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 < κ → 2*Real.pi*κ ≤ γ/2 → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (u : UnitTorusL2), ∀ᵐ x ∂ν, ‖boost (matrixHeat G hG) (sq_pos_of_pos hw) u x‖ ≤
        (B/w^4 * Real.exp κ)*W x w κ u := by
  obtain ⟨L,γ,hL,hγ,hl⟩ := WarmLine.exponential
  obtain ⟨D,hD,hr⟩ := Contact.weighted_row hγ hL
  refine ⟨D,γ,hD,hγ,?_⟩
  intro w κ hw hu hp hk h G hG u
  filter_upwards [WarmLine.corrVector_inner hG (sq_pos_of_pos hw) u] with x hx
  rw [← hx]
  have hv : ∀ᵐ p ∂ν, ‖WarmLine.corrVector hG (sq_pos_of_pos hw) x p‖ ≤
      L/w^6*Real.exp (-γ*(dist x p/w)) := by
    filter_upwards [WarmLine.corrVector_ae hG (sq_pos_of_pos hw) x] with p hz
    rw [hz,Complex.norm_conj]
    exact hl hG hw hu hp _ _
  exact (Contact.inner_weight (radial x w κ) _ _).trans
    (mul_le_mul_of_nonneg_right (hr hw x _ hv (-radial x w κ) κ (Contact.radial_left hw hu hk h x))
      (W_nn x w κ u))

end Critical.Shield.Spatial.Warm
