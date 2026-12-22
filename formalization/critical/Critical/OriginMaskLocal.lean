import Critical.OriginMaskPhase

/-! Local second moments of the screened inverse applied to a
constant, a phased first difference, or a phased second difference.
The exponential summation loses no power of the radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ : ℝ} {x : UnitTorus}

theorem LocalizedSource.slice_bound {f : H} (hf : LocalizedSource x σ C f)
    (hs : 0 < σ) (hc : 0 ≤ C) (b : Cover σ) (i : Fin b.n) :
    ‖slice b i f‖ ≤ 16*σ^2*(C*(2+dist x (b.center i)/σ)^2) := by
  let M := C*(2+dist x (b.center i)/σ)^2
  have hi : (∫ y in site b i, ‖f y‖^2) ≤ ∫ _y in site b i, M^2 := by
    refine integral_mono_ae ((Lp.memLp f).norm.integrable_sq.integrableOn)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_of_ae (s := site b i) hf,ae_restrict_mem (site_meas b i)]
      with y hy hh
    have hh' : dist y x ≤ σ+dist x (b.center i) := by
      exact (dist_triangle_right _ _ _).trans (add_le_add (site_radius b i hh) le_rfl)
    have hd := div_le_div_of_nonneg_right hh' hs.le
    rw [add_div,div_self hs.ne'] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) (hy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hd]) 2) hc)) 2
  rw [setIntegral_const,smul_eq_mul] at hi
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [site_integral]
  exact (hi.trans (mul_le_mul_of_nonneg_right (site_volume b i hs)
    (sq_nonneg _))).trans_eq (by unfold M; ring)

private theorem weigh (hk : 0 < κ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-(2*κ/3)*r)*(2+r)^2 ≤ (2+6/κ)^2*Real.exp (-(κ/3)*r) := by
  have hl := Real.add_one_le_exp (κ/6*r)
  have he : 2+r ≤ (2+6/κ)*Real.exp (κ/6*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    have hh : 6/κ*(κ/6*r) = r := by field_simp; ring
    linarith only [hh,show 0 ≤ 6/κ by positivity,mul_nonneg hk.le hr]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
    (Real.exp_pos _).le) ?_
  rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf
  exact le_rfl

def volumeGreen (δ κ : ℝ) :=
  localGreen δ κ 2 * 16*(2+6/κ)^2*packing (κ/3)

theorem volumeGreen_nonneg (hd : 0 < δ) (κ : ℝ) : 0 ≤ volumeGreen δ κ :=
  mul_nonneg (mul_nonneg (mul_nonneg (green_nonneg hd κ 2) (by norm_num))
    (sq_nonneg _)) (packing_nonneg _)

theorem LocalizedSource.inverse {f : H} (hf : LocalizedSource x σ C f)
    (hs : 0 < σ) (hu : σ ≤ 1) (hc : 0 ≤ C)
    (hd : 0 < δ) (hk : 0 < κ) {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p : Medium a d (σ^2) δ} (ht : p.Transfer σ κ) :
    ballNorm x (2*σ) (p.step.R f) ≤ volumeGreen δ κ * σ^4 * C := by
  obtain ⟨b⟩ := Seed.cover hs
  have hh (i : Fin b.n) :
      Real.exp (-(2*κ/3)*(dist x (b.center i)/σ))*‖slice b i f‖ ≤
      (16*σ^2*C*(2+6/κ)^2)*Real.exp (-(κ/3)*(dist x (b.center i)/σ)) := by
    refine (mul_le_mul_of_nonneg_left (hf.slice_bound hs hc b i)
      (Real.exp_pos _).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left
      (weigh hk (div_nonneg (show 0 ≤ dist x (b.center i) from dist_nonneg) hs.le))
      (show 0 ≤ 16*σ^2*C by positivity)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum] at he
  have hg := green_nonneg hd κ 2
  refine (ball_sum hs hu hd hk ht b f x 2).trans
    ((mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
      (decay_sum b hs hu (by positivity) x) (by positivity))) (by positivity)).trans_eq ?_)
  unfold volumeGreen
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
