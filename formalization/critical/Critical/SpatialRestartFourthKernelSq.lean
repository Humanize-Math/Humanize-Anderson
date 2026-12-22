import Critical.SpatialRestartFourthDyadic

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticKernelSqFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def weighted (a : ℝ) (x : UnitTorus) (f : Field) (n : ℕ) :=
  ∫ z, window a x z * ‖f z‖^n

theorem weighted_nn (a : ℝ) (x : UnitTorus) (f : Field) (n : ℕ) :
    0 ≤ weighted a x f n :=
  integral_nonneg fun z => mul_nonneg (window_nn _ _ _) (by positivity)

theorem weighted_sq (a : ℝ) (x : UnitTorus) (f : Field)
    (hB : 0 < B) (hb : (∫ z, window a x z) ≤ B) :
    (weighted a x f 2)^2 ≤ B * weighted a x f 4 := by
  let b := weighted a x f 2
  have hw : Continuous (window a x) := by unfold window; fun_prop
  have h : ∀ z, (2*B*b)*(window a x z*‖f z‖^2) ≤
      b^2 * window a x z + B^2 * (window a x z*‖f z‖^4) := by
    intro z
    linarith only [mul_nonneg (window_nn a x z) (sq_nonneg (b - B*‖f z‖^2))]
  have hh := integral_mono (μ := ν) (ci (by fun_prop)) (ci (by fun_prop)) h
  rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  change 2*B*b*b ≤ b^2 * (∫ z, window a x z) + B^2 * weighted a x f 4 at hh
  refine le_of_mul_le_mul_left ?_ hB
  change B * b^2 ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_left hb (sq_nonneg b)]

theorem window_mass (hk : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s : ℝ}, 0 < s → ∀ x : UnitTorus,
      (∫ z, window (κ/(6*s)) x z) ≤ B*s^4 := by
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le (by positivity : 0 < κ/6)
  refine ⟨D+1,by positivity,?_⟩
  intro s hs x
  have hx (z : UnitTorus) : dist x (x+z) = dist z 0 := by
    rw [dist_comm]; simpa only [add_zero] using dist_add_left x z 0
  rw [← integral_add_left_eq_self (μ := ν) (window (κ/(6*s)) x) x]
  refine le_trans (le_of_eq ?_) ((hd hs).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)))
  apply integral_congr_ae
  filter_upwards with z
  rw [window,hx]
  congr 1
  ring

theorem W_shell (hs : Small s) (hk : 0 < κ) (f : Field) (x y : UnitTorus) :
    (window (κ/(6*s)) x y * W y s κ (l2 f))^2 ≤ weighted (κ/(6*s)) x f 2 := by
  let a := κ/(6*s)
  let v := Decay.weight (radial y s κ) (l2 f)
  have hc : Continuous (window a x) := by unfold window; fun_prop
  have hi : Integrable (fun z => ‖v z‖^2) ν := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp v).1).mp (Lp.memLp v)
  change (window a x y * ‖v‖)^2 ≤ ∫ z, window a x z * ‖f z‖^2
  rw [mul_pow,← complexL2_integral_norm_sq,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) (ci (by fun_prop)) ?_
  filter_upwards [l2_ae f,torusMultiplication_coe
    (unitTorusExponentialWeight (radial y s κ)) (l2 f)] with z hz hv
  unfold v Decay.weight
  rw [hv,hz,norm_mul]
  change window a x y ^ 2 * (‖(Real.exp (-screeningDistanceWeight y s κ z):ℂ)‖ * ‖f z‖)^2 ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,← mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hpos := hs.pos
  have ha : 0 ≤ a := by unfold a; positivity
  have he : Real.exp (-screeningDistanceWeight y s κ z) ≤ window a y z := by
    apply Real.exp_le_exp.mpr
    have hh := (screeningDistanceWeight_bounds y z hs.pos hs.unit hk.le).1
    rw [dist_comm z y] at hh
    refine (neg_le_neg hh).trans ?_
    unfold a
    have hd := dist_nonneg (x := y) (y := z)
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hk.le hd) hpos.le]
  have hw := (mul_le_mul_of_nonneg_left he (window_nn a x y)).trans (window_tri ha x y z)
  exact (pow_le_pow_left₀ (mul_nonneg (window_nn _ _ _) (Real.exp_pos _).le) hw 2).trans
    (pow_le_of_le_one (window_nn _ _ _) (window_unit ha _ _) (by decide))

end Critical.Shield.Spatial.Quartic
