import Critical.SpatialRestartFourthRadial
import Critical.SpatialRestartFourthSchur
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


def tax (κ : ℝ) := Real.exp (-(κ + 2*(κ*(1+2*Real.pi))))

theorem tax_pos (κ : ℝ) : 0 < tax κ := Real.exp_pos _

def wages (s κ : ℝ) (u : UV) : Field :=
  ⟨fun x => (W x s κ u:ℂ),Complex.continuous_ofReal.comp (W_cts s κ u)⟩

theorem wages_norm (s κ : ℝ) (u : UV) (x : UnitTorus) :
    ‖wages s κ u x‖ = W x s κ u := by
  change ‖(W x s κ u:ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (W_nn x s κ u)]

theorem wages_mass (s κ : ℝ) (u : UV) :
    mass (wages s κ u) = cost s κ u ^ 4 := by
  rw [mass,cost_pow]
  simp_rw [wages_norm]

theorem average_amp (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : a*s ≤ κ) (x : UnitTorus) (u : UV) :
    s^4 * tax κ * (∫ y, window a x y * ‖u y‖^2) ≤
      weighted a x (wages s κ u) 2 := by
  let k (z y : UnitTorus) := window a x z * (amp s κ z y ^ 2 * ‖u y‖^2)
  have hc : Continuous (window a x) := by unfold window; fun_prop
  have hi : Integrable (Function.uncurry k) ((ν).prod ν) := by
    refine ((integrable_const (1:ℝ)).mul_prod (square_integrable u)).mono' ?_ ?_
    · exact (hc.comp continuous_fst).aestronglyMeasurable.mul
        (((amp_cts s κ).pow 2).aestronglyMeasurable.mul (square_integrable u).1.snd)
    filter_upwards with p
    simp only [Function.uncurry,k,norm_mul,Real.norm_of_nonneg (window_nn _ _ _),
      Real.norm_of_nonneg (sq_nonneg _),one_mul]
    exact (mul_le_of_le_one_left (by positivity) (window_unit ha _ _)).trans
      (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (amp_nn _ _ _ _) (amp_small hs hk _ _)))
  have he (z) : (∫ y, k z y) = window a x z * ‖wages s κ u z‖^2 := by
    rw [wages_norm,W2]
    exact integral_const_mul _ _
  have hx : Integrable (fun y => window a x y * ‖u y‖^2) ν := by
    refine (square_integrable u).mono' (hc.aestronglyMeasurable.mul (square_integrable u).1) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (window_nn _ _ _),Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (window_unit ha _ _)
  rw [weighted,←integral_const_mul]
  simp_rw [←he]
  rw [integral_integral_swap hi]
  refine integral_mono (hx.const_mul _) hi.integral_prod_right ?_
  intro y
  change _ ≤ ∫ z, k z y
  unfold k
  simp_rw [←mul_assoc]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (cover_amp hs hk ha hu x y) (sq_nonneg _)


set_option maxHeartbeats 49000 in
theorem amp_dom (hs : Small s) (hk : 0 ≤ κ) (hu : 3*(a*s) ≤ κ)
    (y z : UnitTorus) : amp s κ y z ≤ window a y z := by
  have hp := hs.pos
  have hh := (screeningDistanceWeight_bounds y z hp hs.unit hk).1
  rw [dist_comm z y] at hh
  change Real.exp (-screeningDistanceWeight y s κ z) ≤ Real.exp (-a * dist y z)
  refine Real.exp_le_exp.mpr ((neg_le_neg hh).trans ?_)
  rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu (dist_nonneg : 0 ≤ dist y z),
    mul_nonneg hk (dist_nonneg : 0 ≤ dist y z)]

theorem square_mul_cts (u : UV) (g : UnitTorus → ℝ) (hg : Continuous g) :
    Integrable (fun z => g z * ‖u z‖^2) ν :=
  (square_integrable u).bdd_mul hg.aestronglyMeasurable
    ⟨‖(⟨g,hg⟩ : C(UnitTorus,ℝ))‖,fun z => ContinuousMap.norm_coe_le_norm (⟨g,hg⟩ : C(UnitTorus,ℝ)) z⟩


set_option maxHeartbeats 45000 in
theorem window_dom (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : 3*(a*s) ≤ κ) (x y z : UnitTorus) :
    window a x y ^ 2 * amp s κ y z ^ 2 ≤ window a x z := by
  rw [←mul_pow]
  have hl := (mul_le_mul_of_nonneg_left (amp_dom hs hk hu y z)
    (window_nn a x y)).trans (window_tri ha x y z)
  exact (pow_le_pow_left₀ (mul_nonneg (window_nn _ _ _) (amp_nn _ _ _ _)) hl 2).trans
    (pow_le_of_le_one (window_nn _ _ _) (window_unit ha _ _) (by decide))

set_option maxHeartbeats 45000 in
theorem amp_left (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : 3*(a*s) ≤ κ) (x y : UnitTorus) (u : UV) :
    (window a x y * W y s κ u)^2 ≤ ∫ z, window a x z * ‖u z‖^2 := by
  have hc : Continuous (window a x) := by unfold window; fun_prop
  have hp' : Continuous (fun z : UnitTorus => (y,z)) := by fun_prop
  have hd := (amp_cts s κ).comp hp'
  simp only [Function.comp_def,Function.uncurry] at hd
  rw [mul_pow,W2,← integral_const_mul]
  have hi := square_mul_cts u (fun z => amp s κ y z ^ 2) (hd.pow 2)
  have he (z) : window a x y ^ 2 * (amp s κ y z ^ 2 * ‖u z‖^2) ≤ window a x z * ‖u z‖^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (window_dom hs hk ha hu x y z) (sq_nonneg _)
  exact integral_mono (hi.const_mul (window a x y ^ 2)) (square_mul_cts u _ hc) he

set_option maxHeartbeats 45000 in
theorem weighted_amp (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : 3*(a*s) ≤ κ) (x y : UnitTorus) (u : UV) :
    s^4 * tax κ * (window a x y * W y s κ u)^2 ≤
      weighted a x (wages s κ u) 2 := by
  have hp := hs.pos
  have hh : a*s ≤ κ := by linarith only [hu,hk]
  exact (mul_le_mul_of_nonneg_left (amp_left hs hk ha hu x y u)
    (mul_nonneg (pow_nonneg hp.le 4) (tax_pos κ).le)).trans (average_amp hs hk ha hh x u)

end Critical.Shield.Spatial.Quartic
