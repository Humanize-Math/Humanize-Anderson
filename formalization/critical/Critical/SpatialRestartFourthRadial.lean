import Critical.SpatialRestartFourthRemote
import Critical.SeedVolume
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticRadialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {u : UV}

def amp (s κ : ℝ) (x y : UnitTorus) := Real.exp (radial x s κ y)

theorem amp_nn (s κ : ℝ) (x y : UnitTorus) : 0 ≤ amp s κ x y := (Real.exp_pos _).le

theorem amp_small (hs : Small s) (hk : 0 ≤ κ) (x y : UnitTorus) :
    amp s κ x y ≤ 1 := by
  refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
  exact le_trans (by have := hs.pos; positivity) (screeningDistanceWeight_bounds x y hs.pos hs.unit hk).1

theorem amp_cts (s κ : ℝ) : Continuous (Function.uncurry (amp s κ)) := by
  have he (z : UnitTorus × UnitTorus) :
      Function.uncurry (amp s κ) z = Real.exp (radial 0 s κ (z.2 - z.1)) := by
    have hh := shift_gauge z.1 z.2 z.1 s κ
    simpa only [amp,Function.uncurry,sub_self] using (congrArg Real.exp hh).symm
  rw [funext he]
  exact ((radial 0 s κ).continuous.comp (continuous_snd.sub continuous_fst)).rexp

theorem W2 (s κ : ℝ) (u : UV) (x : UnitTorus) :
    W x s κ u ^ 2 = ∫ y, amp s κ x y ^ 2 * ‖u y‖^2 := by
  rw [W,←complexL2_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight (radial x s κ)) u] with y hy
  rw [Decay.weight,hy,norm_mul,mul_pow]
  change ‖(amp s κ x y:ℂ)‖^2 * _ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (amp_nn _ _ _ _)]

theorem square_integrable (u : UV) : Integrable (fun z => ‖u z‖^2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)

theorem cover_amp (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : a*s ≤ κ) (x y : UnitTorus) :
    s^4 * Real.exp (-(κ + 2*(κ*(1+2*Real.pi)))) * window a x y ≤
      ∫ z, window a x z * amp s κ z y ^ 2 := by
  let c := Real.exp (-(κ + 2*(κ*(1+2*Real.pi))))
  let g (z : UnitTorus) := window a x z * amp s κ z y ^ 2
  have hc : Continuous g := (show Continuous (window a x) by unfold window; fun_prop).mul
    (((amp_cts s κ).comp (continuous_id.prodMk continuous_const)).pow 2)
  have he : s^4 ≤ (ν).real (Metric.ball y s) := by
    rw [Seed.ball_volume y hs.pos]
    exact pow_le_pow_left₀ hs.pos.le (le_min hs.unit (by linarith only [hs.pos])) 4
  have hf : 0 ≤ c := (Real.exp_pos _).le
  have hh (z : UnitTorus) (hz : z ∈ Metric.ball y s) : c * window a x y ≤ g z := by
    have hd := (Metric.mem_ball.mp hz).le
    have hx : a*dist x z ≤ a*dist x y + κ := by
      have hh := dist_triangle x y z
      rw [dist_comm y z] at hh
      linarith only [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hd ha,hu]
    have hy : screeningDistanceWeight z s κ y ≤ κ*(1+2*Real.pi) := by
      have hp := hs.pos
      rw [dist_comm] at hd
      refine (screeningDistanceWeight_bounds z y hp hs.unit hk).2.trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*Real.pi))) (by positivity : 0 ≤ κ/s)).trans_eq ?_
      field_simp
      ring
    unfold c g window amp
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    change _ ≤ -a*dist x z + (-screeningDistanceWeight z s κ y + -screeningDistanceWeight z s κ y)
    linarith only [hx,hy]
  refine le_trans (le_of_eq (show _ = s^4*(c*window a x y) from mul_assoc _ _ _)) ?_
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg hf (window_nn _ _ _))).trans ?_
  rw [← smul_eq_mul,←setIntegral_const]
  refine (setIntegral_mono_on (integrable_const _) (ci hc).integrableOn Metric.isOpen_ball.measurableSet hh).trans ?_
  exact setIntegral_le_integral (ci hc) (.of_forall fun _ => mul_nonneg (window_nn _ _ _) (sq_nonneg _))

end Critical.Shield.Spatial.Quartic
