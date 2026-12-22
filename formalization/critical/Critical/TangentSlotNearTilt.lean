import Critical.TangentThermalJoint

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearTiltInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearTiltVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

def splitRay (a : Fn) : Fn := ⟨fun x => a x/2, by fun_prop⟩

def shade (a b : Fn) (u : Ends) := Real.exp (a u.1/2)*Real.exp (b u.2/2)

theorem shade_pos (u : Ends) : 0 < shade a b u := by unfold shade; positivity

theorem shade_split (u : Ends) :
    fee (splitRay a) (splitRay b) u * shade a b u ^ 2 = fee a b u := by
  have he (v : ℝ) : Real.exp v = Real.exp (v/2)^2 := by rw [sq,←Real.exp_add,add_halves]
  change Real.exp (a u.1/2)^2 * Real.exp (b u.2/2)^2 *
      (Real.exp (a u.1/2)*Real.exp (b u.2/2))^2 = Real.exp (a u.1)^2 * Real.exp (b u.2)^2
  rw [he (a u.1),he (b u.2)]
  ring

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y c : ℝ} {M : Z → Op}

theorem shaded_moment (hp : p ≠ 0) (hT : StronglyMeasurable M) (hc : 0 ≤ c) (hy : 0 ≤ Y)
    (hb : ∀ u, Bound μ (2*p) (fun z => shade a b u * (c * ‖physicalHeatSmoothedKernel ht (M z) u‖)) Y) :
    Bound μ (2*p) (fun z => c * Real.sqrt (energy ht (M z) a b))
      (Real.sqrt (mass (splitRay a) * mass (splitRay b)) * Y) := by
  let F : Z × Ends → ℝ := fun z => shade a b z.2 * (c * ‖physicalHeatSmoothedKernel ht (M z.1) z.2‖)
  have hm : StronglyMeasurable F := by
    have hu : StronglyMeasurable (fun z : Z × Ends => (M z.1,z.2)) :=
      (hT.comp_measurable measurable_fst).prodMk measurable_snd.stronglyMeasurable
    have h₀ : Continuous (fun z : Op × Ends => c * ‖physicalHeatSmoothedKernel ht z.1 z.2‖) := by
      have hh := continuous_physicalHeatVector (L:=1) ht
      exact continuous_const.mul (((hh.comp continuous_snd.fst).inner
        (continuous_fst.clm_apply (hh.comp continuous_snd.snd))).norm)
    have hz := ((show Continuous (shade a b) by unfold shade;fun_prop).stronglyMeasurable.comp_measurable measurable_snd).mul (h₀.comp_stronglyMeasurable hu)
    simp only [Function.comp_def] at hz
    exact hz
  have hx : ∀ u, Bound μ (2*p) (fun z => F (z,u)) Y := by
    intro u
    exact hb u
  have he := Bound.rms (F:=F) (μ:=μ) (ρ:=tilted (splitRay a) (splitRay b)) hp hy hm.aestronglyMeasurable hx
  have h₀ (z : Z) : Real.sqrt (∫ u, ‖F (z,u)‖^2 ∂tilted (splitRay a) (splitRay b)) =
      c * Real.sqrt (energy ht (M z) a b) := by
    rw [averaging]
    simp only [F,Real.norm_of_nonneg (mul_nonneg (shade_pos a b _).le (mul_nonneg hc (norm_nonneg _))),mul_pow]
    simp_rw [←mul_assoc (fee (splitRay a) (splitRay b) _) (shade a b _ ^ 2),shade_split,mul_left_comm (fee a b _) (c^2)]
    rw [integral_const_mul,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]
    rfl
  simp only [volume_eq,h₀] at he
  exact he

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
