import Critical.AlarmBlocks
import FixedMass.CoreStripPhysicalRates

/-! Quadratic log-Laplace asymptotics at a screened cutoff from the
block decomposition, covariance mass and diagonal test.  The bounds
are those on tensors evaluated before the observation scale. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass MeasureTheory ProbabilityTheory Filter
open scoped Topology
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {μ : ℕ → Measure Z} {k : ℕ}
  {F : ℕ → Z → ℝ} {L m : ℕ → ℝ} {M D v : ℝ}

structure Screened (μ : ℕ → Measure Z) (F : ℕ → Z → ℝ) (L : ℕ → ℝ) (v D : ℝ) where
  k : ℕ
  p : ℕ
  A : ℝ
  B : ℝ
  cell : ∀ n, Blocks (μ n) k (F n)
  diag : ℕ → ℝ
  cov : ℕ → ℂ
  error : ℕ → ℝ
  mass : Tendsto (fun n => (L n:ℂ)*cov n) atTop (𝓝 (v:ℂ))
  test : Tendsto diag atTop (𝓝 D)
  small : Tendsto (fun n => L n * error n) atTop (𝓝 0)
  replace : ∀ᶠ n in atTop, ‖(ProbabilityTheory.variance (F n) (μ n):ℂ) -
    (diag n:ℂ)*cov n‖ ≤ error n
  /-- This allowance also covers boxes of side L³ with an O(L)
  buffer, instead of the logarithmic buffer and side L². -/
  amp : ∀ᶠ n in atTop, (cell n).B ≤ A*(1+Real.log (L n))^p*(L n)^(-20:ℝ)
  localize : ∀ᶠ n in atTop, (cell n).d ≤ B*(L n)^(-20:ℝ)
  strip : ∀ᶠ n in atTop,
    max (ProbabilityTheory.variance (cell n).strip (μ n)) (cell n).cost ≤
      A*(1+Real.log (L n))^p*(L n)^(-3:ℝ)

namespace Screened

private theorem scale_small {b : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hb : ∀ n, 0 ≤ b n) (A : ℝ) (p : ℕ)
    (hu : ∀ᶠ n in atTop, b n ≤ A*(1+Real.log (L n))^p*(L n)^(-3:ℝ)) :
    Tendsto (fun n => L n * Real.sqrt (L n) * b n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_coarse_stripMoment_envelope A p).comp hl)
  · filter_upwards [hl.eventually_ge_atTop (0:ℝ)] with n hn
    exact mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) (hb n)
  · filter_upwards [hu,hl.eventually_ge_atTop (0:ℝ)] with n h hn
    exact mul_le_mul_of_nonneg_left h (mul_nonneg hn (Real.sqrt_nonneg _))

private theorem scale_power {b : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hb : ∀ n, 0 ≤ b n) (A : ℝ) (p : ℕ) {r : ℝ} (hr : r ≤ -3)
    (hu : ∀ᶠ n in atTop, b n ≤ A*(1+Real.log (L n))^p*(L n)^r) :
    Tendsto (fun n => L n * Real.sqrt (L n) * b n) atTop (𝓝 0) := by
  apply scale_small hl hb |A| p
  filter_upwards [hu,hl.eventually_ge_atTop (1:ℝ)] with n h hn
  have hp := Real.log_nonneg hn
  have hs := zero_lt_one.trans_le hn
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hn hr) (by positivity) (by positivity))

variable (d : Screened μ F L v D)

private theorem sqrt_top (hl : Tendsto L atTop atTop) :
    Tendsto (fun n => Real.sqrt (L n)) atTop atTop := by
  simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
    (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp hl

theorem tilt (hl : Tendsto L atTop atTop) (θ : ℝ) :
    Tendsto (fun n => (d.cell n).bound (Real.sqrt (L n)) (θ*L n)) atTop (𝓝 0) := by
  have hs := sqrt_top hl
  have hx := scale_power hl (fun n => (d.cell n).pos.1) d.A d.p
    (by norm_num : (-20:ℝ) ≤ -3) d.amp
  have hy := scale_power hl (fun n => (d.cell n).pos.2) d.B 0
    (by norm_num : (-20:ℝ) ≤ -3) (by simpa only [pow_zero,mul_one] using d.localize)
  have hz : Tendsto (fun n => L n*(d.cell n).B) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hx
    · filter_upwards [hl.eventually_ge_atTop (0:ℝ)] with n hn
      exact mul_nonneg hn (d.cell n).pos.1
    · filter_upwards [hl.eventually_ge_atTop (0:ℝ),hs.eventually_ge_atTop (1:ℝ)] with n hn hh
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn hh) (d.cell n).pos.1
  have hi : Tendsto (fun n => (1-2/Real.sqrt (L n))⁻¹) atTop (𝓝 1) := by
    have hu := (tendsto_inv_atTop_zero.comp hs).const_mul (2:ℝ)
    have hh : Tendsto (fun n => 1-2/Real.sqrt (L n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero,sub_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).sub hu
    simpa only [inv_one] using hh.inv₀ one_ne_zero
  let c : ℝ := Fintype.card (Fin (d.k+1))
  have h := ((hi.abs.mul (hz.const_mul |θ|)).add (hx.const_mul (|c| * |θ|))).add
    (hy.const_mul |θ|)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_ge_atTop (0:ℝ)] with n hn
  simp only [Blocks.bound,c,abs_mul,abs_of_nonneg hn,abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

include d in
theorem mgf_bound [∀ n, IsProbabilityMeasure (μ n)] (hl : Tendsto L atTop atTop)
    (hv : 0 ≤ v) (hd : 0 ≤ D) (θ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, mgf (F n) (μ n) (θ*L n) ≤ Real.exp ((θ^2*(v*D)/2+η)*L n) := by
  let S n := max (ProbabilityTheory.variance (d.cell n).strip (μ n)) (d.cell n).cost
  let C : ℝ := Fintype.card (Fin (d.k+1))
  have he := eventually_normalized_log_mgf_of_coarse_covariance L (fun _ => 1)
    (fun n => (d.cell n).bound (Real.sqrt (L n)) (θ*L n))
    (fun n => ProbabilityTheory.variance (F n) (μ n))
    (fun n => ProbabilityTheory.variance (d.cell n).core (μ n))
    (fun n => ProbabilityTheory.variance (d.cell n).strip (μ n))
    S (fun n => (d.cell n).d) (fun n => Real.log (mgf (F n) (μ n) (θ*L n)))
    d.cov d.diag d.error (θ := θ) (colours := C) (A := d.A) (B := d.B) d.p hη
    (mul_nonneg hd hv) hl (.of_forall fun _ => one_ne_zero) (d.tilt hl θ)
    d.mass d.test d.small d.replace (.of_forall fun _ => variance_nonneg _ _)
    (d.strip.mono fun _ hn => ⟨variance_nonneg _ _,le_max_left _ _,hn⟩)
    (d.localize.mono fun n hn => ⟨(d.cell n).pos.2,hn⟩) (.of_forall fun n => (d.cell n).compare)
    (by
      filter_upwards [(sqrt_top hl).eventually_gt_atTop (2:ℝ)] with n hn
      rw [mul_one]
      exact ((d.cell n).finite hn (θ*L n)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (by positivity))) le_rfl) (by positivity)))
  filter_upwards [he,hl.eventually_gt_atTop (0:ℝ)] with n hn hL
  rw [one_pow,mul_one,show θ^2/2*(v*D) = θ^2*(v*D)/2 by ring] at hn
  exact (Real.log_le_iff_le_exp (mgf_pos ((d.cell n).integrable _))).mp ((div_le_iff₀ hL).mp hn)

end Screened

def screenedProjections [∀ n, IsProbabilityMeasure (μ n)]
    (hl : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 M)) (hp : 0 < M)
    (f : ℕ → EuclideanRealL2) (X : ℕ → Z → ℕ → ℝ)
    (d : ∀ (s : Finset ℕ) (q : s → ℚ), Screened μ
      (fun n z => ∑ i : s, (q i : ℝ) * X n z i) L (variance M) (‖∑ i : s, (q i : ℝ) • f i‖^2))
    (bad : ℕ → ℕ → Set Z)
    (hb : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
      μ n (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) :
    Projections μ L m M where
  length := hl
  limit := hm
  pos := hp
  X := X
  f := f
  integrable s q n θ := ((d s q).cell n).integrable _
  quadratic s q θ _ hη := (d s q).mgf_bound hl (by unfold variance; positivity) (sq_nonneg _) θ hη
  bad := bad
  negligible := hb

end Critical.Shield.Alarm

