import Critical.JointResidualGeometry
import FixedMass.NonlinearGeometricFiniteTail

/-! Scale summation for the actual moderate-deviation threshold.
Polynomial losses in the separation of the two test points are allowed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

def logMass (b z : ℝ) := 1+|Real.log b|+|Real.log z|

theorem logMass_large (b z : ℝ) : 1 ≤ logMass b z :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

private theorem logMass_decay {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (z : ℝ) (p : ℕ) :
    b^2 * logMass b z ^ p ≤
      (p.factorial : ℝ)*Real.exp 1 * (1+|Real.log z|)^p := by
  have he : logMass b z ≤ (1+|Real.log b|)*(1+|Real.log z|) := by
    unfold logMass
    linarith only [mul_nonneg (abs_nonneg (Real.log b)) (abs_nonneg (Real.log z))]
  have hf : (1+|Real.log b|)^p ≤ (p.factorial:ℝ)*Real.exp (1+|Real.log b|) :=
    ((div_le_iff₀ (by positivity : 0 < (p.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp _ (by positivity) p)).trans_eq (mul_comm _ _)
  have hg : b^2 ≤ b := by nlinarith
  refine (mul_le_mul hg (pow_le_pow_left₀ (zero_le_one.trans (logMass_large b z)) he p)
    (pow_nonneg (zero_le_one.trans (logMass_large b z)) _) hb.le).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) hb.le).trans_eq ?_
  rw [abs_of_nonpos (Real.log_nonpos hb.le hu),Real.exp_add,Real.exp_neg,Real.exp_log hb]
  field_simp

private theorem scale_bound {b z C D A k N : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hz : 0 < z) (hc : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hd : D ≤ A*logMass b z) (r : ℕ) :
    (1+|Real.log z|)^r * nonlinearIncrementThreshold C k N z b * D^2 ≤
      (C*A^2*z)*((k/Real.sqrt N)*logMass b z^(r+6) +
        2*z*(b^2*logMass b z^(r+6))) := by
  let U := logMass b z
  have hp : 1 ≤ U := logMass_large b z
  have hp' := zero_le_one.trans hp
  have ht : 1+|Real.log z| ≤ U := by unfold U logMass; linarith only [abs_nonneg (Real.log b)]
  have he : z^2*b^3 ≤ U^4*(z^2*b^2) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hu (by decide)) (sq_nonneg _)
  unfold nonlinearIncrementThreshold
  change _ * (C * (U^4 * _ + _)) * _ ≤ _
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) ht r)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hc) (by positivity) (by positivity))
      (pow_le_pow_left₀ hD hd 2) (by positivity) (by positivity)).trans_eq ?_
  unfold U
  rw [pow_add]
  ring

theorem logMass_upper {f N z b : ℝ} (hf : 0 < f) (hn : 1 ≤ N)
    (hz : roughThreshold f N 4 ≤ z) (hu : z ≤ 1)
    (hb : |Real.log b| ≤ 20*Real.log N) :
    logMass b z ≤ (22+|Real.log f|)*(1+Real.log N) := by
  have hp := zero_lt_one.trans_le hn
  have he := Real.log_le_log (div_pos hf hp) (strength_div_le_of_roughThreshold_le hf hn hz)
  rw [Real.log_div hf.ne' hp.ne'] at he
  unfold logMass
  rw [abs_of_nonpos (Real.log_nonpos ((threshold hf hn).le.trans hz) hu)]
  linarith only [he,hb,Real.log_nonneg hn,neg_le_abs (Real.log f),abs_nonneg (Real.log f),
    mul_nonneg (abs_nonneg (Real.log f)) (Real.log_nonneg hn)]

theorem scale_small {C f A : ℝ} (hc : 0 ≤ C) (hf : 0 < f) (k r : ℕ) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {z b D : ℝ}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      0 < b → b ≤ 1 → |Real.log b| ≤ 20*Real.log N → 0 ≤ D →
      D ≤ A*logMass b z →
      (1+|Real.log z|)^r * nonlinearIncrementThreshold C ((1+Real.log N)^k) N z b *
        D^2 ≤ z/16 := by
  let p := r+6
  let T := 22+|Real.log f|
  let E := (p.factorial:ℝ)*Real.exp 1
  have ht : 0 ≤ T := by unfold T; positivity
  have h₀ : Tendsto (fun N => C*A^2*T^p*((1+Real.log N)^(k+p)/Real.sqrt N)) atTop (𝓝 0) := by
    have hh := (tendsto_coarse_logPower_mul_rpow (k+p)
      (by norm_num : (1:ℝ)/4 ≤ 1/2)).const_mul (C*A^2*T^p)
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    rw [Real.rpow_neg hN,div_eq_mul_inv _ (Real.sqrt N),Real.sqrt_eq_rpow]
  have h₁ := (tendsto_mul_nonlinear_small_log_power p).const_mul (2*C*A^2*E)
  rw [mul_zero] at h₁
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h₁.eventually_le_const (by norm_num : (0:ℝ) < 1/32))
  refine ⟨η,hη,?_⟩
  filter_upwards [h₀.eventually_le_const (by norm_num : (0:ℝ) < 1/32),
    eventually_ge_atTop (1:ℝ)] with N hh hn
  intro z b D hz hη' hz' hb hu hl hD hd
  have hpos := (threshold hf hn).trans_le hz
  have ht' : 0 ≤ 1+Real.log N := add_nonneg zero_le_one (Real.log_nonneg hn)
  have he : 2*C*A^2*E*(z*(1+|Real.log z|)^p) ≤ 1/32 := h ⟨hpos,hη'⟩
  have hm := pow_le_pow_left₀ (zero_le_one.trans (logMass_large b z))
    (logMass_upper hf hn hz hz' hl) p
  have hr := logMass_decay hb hu z p
  refine (scale_bound hb hu hpos hc hD (pow_nonneg ht' k) hd r).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1+Real.log N)^k/Real.sqrt N))
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*z))) (by positivity :
      0 ≤ C*A^2*z)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (add_le_add hh he) hpos.le
  dsimp only [T,E] at hi
  rw [pow_add _ k p] at hi
  rw [mul_pow (22+|Real.log f|)]
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

end PointCut
end Critical.Shield.Method

