import Critical.TangentThermalRadius

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance thermalTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thermalTestVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y c L D : ℝ} {M : Z → Op}

/-- Arbitrary sample-dependent tests are allowed. The only required
information is the cost of their localized heat preimages. -/
theorem random_pair (hp : p ≠ 0) (hT : StronglyMeasurable M) (hc : 0 ≤ c) (hy : 0 ≤ Y)
    (hb : ∀ u, Bound μ (2*p) (fun z => c * ‖physicalHeatSmoothedKernel ht (M z) u‖) Y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (x y : UnitTorus)
    (hL : 0 ≤ L) (hD : 0 ≤ D) {V : Z → ℂ}
    (hv : ∀ᵐ z ∂μ, ∃ f g : H, ‖Decay.weight (screeningDistanceWeight x r κ) f‖ ≤ L ∧
        ‖Decay.weight (screeningDistanceWeight y r κ) g‖ ≤ D ∧
        let S := torusFourierHeat (L:=1) t ht.le
        ‖V z‖ ≤ c*‖⟪S f,M z (S g)⟫_ℂ‖) :
    Capped μ (2*p) V ((L*D)*(radialCost hκ * r^4*Y)) := by
  let a := radial x r κ
  let b := radial y r κ
  have hh : Real.sqrt (mass a * mass b) ≤ radialCost hκ*r^4 := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (radialCost_nn hκ) (by positivity),?_⟩
    rw [sq]
    exact mul_le_mul (radial_mass hκ hr hu x) (radial_mass hκ hr hu y)
      (mass_nn b) (mul_nonneg (radialCost_nn hκ) (by positivity))
  have he := (moment ht a b hp hT hc hy hb).mono (mul_le_mul_of_nonneg_right hh hy)
  refine he.capped.weighted (mul_nonneg hL hD) ?_
  filter_upwards [hv] with z hz
  obtain ⟨f,g,hf,hg,hz⟩ := hz
  let f' := Decay.weight (screeningDistanceWeight x r κ) f
  let g' := Decay.weight (screeningDistanceWeight y r κ) g
  have h₀ := weighted_pair ht (M z) a b f' g'
  have hf' : Decay.weight a f' = f := weight_cancel _ _
  have hg' : Decay.weight b g' = g := weight_cancel _ _
  dsimp only at h₀ hz
  rw [hf',hg'] at h₀
  rw [Real.norm_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _))]
  refine hz.trans ((mul_le_mul_of_nonneg_left h₀ hc).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hf
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)) (by positivity) hL)
      hc).trans_eq ?_
  ring

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
