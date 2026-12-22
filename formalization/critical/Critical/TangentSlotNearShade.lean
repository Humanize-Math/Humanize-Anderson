import Critical.TangentSlotNearTilt

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearBudgetVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem shade_le (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (x y : UnitTorus) (u : Ends) :
    shade (radial x r κ) (radial y r κ) u ≤
      Real.exp (-(κ/(3*r)*(dist u.1 x + dist u.2 y))) := by
  change Real.exp (-screeningDistanceWeight x r κ u.1/2) *
    Real.exp (-screeningDistanceWeight y r κ u.2/2) ≤ _
  rw [←Real.exp_add,Real.exp_le_exp,
    show -(κ/(3*r)*(dist u.1 x + dist u.2 y)) =
      -(κ/r*dist u.1 x)/3-(κ/r*dist u.2 y)/3 by ring]
  linarith only [(screeningDistanceWeight_bounds x u.1 hr hu hκ.le).1,
    (screeningDistanceWeight_bounds y u.2 hr hu hκ.le).1]

theorem split_mass (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (x : UnitTorus) :
    mass (splitRay (radial x r κ)) ≤ radialCost (half_pos hκ) * r^4 := by
  have hw (y : UnitTorus) :
      Real.exp (splitRay (radial x r κ) y)^2 ≤ Real.exp (-(κ/2) * (dist x y / r)) := by
    change Real.exp (-screeningDistanceWeight x r κ y/2)^2 ≤ _
    rw [sq,← Real.exp_add,Real.exp_le_exp,dist_comm x y]
    have hh := (screeningDistanceWeight_bounds x y hr hu hκ.le).1
    rw [show -(κ/2) * (dist y x / r) = -(κ/r*dist y x)/2 by ring]
    have he : 0 ≤ κ/r * dist y x := by positivity
    linarith only [hh,he]
  have hi : Continuous (fun y : UnitTorus => Real.exp (-(κ/2) * (dist x y / r))) := by fun_prop
  refine le_trans (integral_mono (((splitRay (radial x r κ)).continuous.rexp.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hw) ?_
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    hi.aestronglyMeasurable]
  have he := (exists_unitHaar_lintegral_exp_distance_le (half_pos hκ)).choose_spec.2 hr x
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  exact (ENNReal.toReal_ofReal (mul_nonneg (radialCost_nn (half_pos hκ)) (pow_nonneg hr.le 4))).le

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y c L D : ℝ} {M : Z → Op}

/-- Arbitrary sample-dependent tests are allowed. The only required
information is the cost of their localized heat preimages. -/
theorem shaded_pair (hp : p ≠ 0) (hT : StronglyMeasurable M) (hc : 0 ≤ c) (hy : 0 ≤ Y)
    (x y : UnitTorus) (hb : ∀ u, Bound μ (2*p) (fun z => shade (radial x r κ) (radial y r κ) u *
      (c * ‖physicalHeatSmoothedKernel ht (M z) u‖)) Y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1)
    (hL : 0 ≤ L) (hD : 0 ≤ D) {V : Z → ℂ}
    (hv : ∀ᵐ z ∂μ, ∃ f g : H, ‖Decay.weight (screeningDistanceWeight x r κ) f‖ ≤ L ∧
        ‖Decay.weight (screeningDistanceWeight y r κ) g‖ ≤ D ∧
        let S := torusFourierHeat (L:=1) t ht.le
        ‖V z‖ ≤ c*‖⟪S f,M z (S g)⟫_ℂ‖) :
    Capped μ (2*p) V ((L*D)*(radialCost (half_pos hκ) * r^4*Y)) := by
  let a := radial x r κ
  let b := radial y r κ
  have hh : Real.sqrt (mass (splitRay a) * mass (splitRay b)) ≤ radialCost (half_pos hκ)*r^4 := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (radialCost_nn (half_pos hκ)) (by positivity),?_⟩
    rw [sq]
    exact mul_le_mul (split_mass hκ hr hu x) (split_mass hκ hr hu y)
      (mass_nn (splitRay b)) (mul_nonneg (radialCost_nn (half_pos hκ)) (by positivity))
  have he := (shaded_moment ht a b hp hT hc hy hb).mono (mul_le_mul_of_nonneg_right hh hy)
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
