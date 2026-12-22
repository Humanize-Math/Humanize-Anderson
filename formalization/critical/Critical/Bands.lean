import Critical.Orders
import Critical.BLTest
import Mathlib.Analysis.Normed.Group.Tannery

/-!
Section 15. Physical Fourier tails from Hilbert--Schmidt bounds.

We use the energy ball 1 + |k|² + |l|² ≤ exp(2s), which is contained
in the two-sided radius-exp(s) projection. Endpoint shells have ratio e.
The input `BandEstimates` supplies the finite-cutoff realization, comparison
laws, the bounded Lipschitz comparison, and Hilbert--Schmidt bounds on the
endpoint and comparison laws. It contains no assumption on a Fourier tail
of the terminal law or on the limiting law.
-/

noncomputable section

open MeasureTheory Filter Topology PAM4D FixedMass
open scoped ENNReal FixedMass

namespace Critical
namespace Bands

private theorem squares (x : Fourier) : Summable (fun k : Mode => ‖x k‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)

private theorem square_eq (x : Fourier) : ‖x‖^2 = ∑' k : Mode, ‖x k‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) x

def multiplier (s t : ℝ) (k : Mode) : ℝ :=
  if energy k ≤ Real.exp (2*s) then factor (t-16) k else 0

variable {t : ℝ}

theorem multiplier_bound (s : ℝ) (ht : 0 ≤ t) (k : Mode) :
    |multiplier s t k| ≤ Real.exp (16*s) := by
  unfold multiplier
  split_ifs with h
  · have he := zero_lt_one.trans_le (energy_ge k)
    rw [abs_of_pos (factor_pos _ _), factor, Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have hh := Real.rpow_le_rpow_of_exponent_le (energy_ge k)
      (show -(t - 16) ≤ ↑(16 : ℕ) by push_cast; linarith)
    rw [Real.rpow_natCast] at hh
    refine hh.trans ((pow_le_pow_left₀ he.le h 16).trans_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · rw [abs_zero]
    exact (Real.exp_pos _).le

/-- Finite-frequency operator from H⁻¹⁶ to H⁻ᵗ. -/
def project (s : ℝ) (ht : 0 ≤ t) (x : Fourier) : Fourier := by
  refine ⟨fun k => (multiplier s t k : ℂ) * x k, memℓp_gen ?_⟩
  have hh : Summable (fun k => ‖(multiplier s t k : ℂ) * x k‖ ^ 2) := by
    refine ((squares x).mul_left ((Real.exp (16*s))^2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) ?_
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (abs_nonneg _) (multiplier_bound s ht k) 2) (sq_nonneg _)
  simpa using hh

theorem project_apply (s : ℝ) (ht : 0 ≤ t) (x : Fourier) (k : Mode) :
    project s ht x k = (multiplier s t k : ℂ) * x k := rfl

theorem project_lip (s : ℝ) (ht : 0 ≤ t) (x y : Fourier) :
    dist (project s ht x) (project s ht y) ≤ Real.exp (16*s) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    mul_pow, square_eq, square_eq, ← (squares (x-y)).tsum_mul_left]
  refine (squares _).tsum_le_tsum (fun k => ?_) ((squares _).mul_left _)
  simp only [lp.coeFn_sub, Pi.sub_apply, project_apply, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (abs_nonneg _) (multiplier_bound s ht k) 2) (sq_nonneg _)

theorem project_cont (s : ℝ) (ht : 0 ≤ t) : Continuous (project s ht) := by
  apply LipschitzWith.continuous (K := ⟨Real.exp (16*s), (Real.exp_pos _).le⟩)
  exact LipschitzWith.of_dist_le_mul (project_lip s ht)

def hsNorm (s : ℝ) (x : Fourier) := ‖project s (le_refl 0) x‖

theorem hsNorm_lip (s : ℝ) (x y : Fourier) :
    |hsNorm s x - hsNorm s y| ≤ Real.exp (16*s) * dist x y := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← dist_eq_norm]
  exact project_lip _ _ _ _

variable (ht : 0 ≤ t) (x y : Fourier)

/-- The weak sample agrees with the stronger sample after reweighting. -/
def Compatible (t : ℝ) (x y : Fourier) : Prop :=
  ∀ k : Mode, x k = (factor (t-16) k : ℂ) * y k

theorem residual (h : Compatible t x y) (s : ℝ) (k : Mode) :
    (x - project s ht y) k = if energy k ≤ Real.exp (2*s) then 0 else x k := by
  simp only [lp.coeFn_sub, Pi.sub_apply, project_apply, multiplier]
  split_ifs <;> simp [← h k]

theorem single_band (h : Compatible t x y) (s S : ℝ) :
    dist x (project s ht y)^2 ≤ dist x (project S ht y)^2 +
      Real.exp (-2*t*s) * (hsNorm S y)^2 := by
  let z := project S (le_refl 0) y
  have hs := (squares z).mul_left (Real.exp (-2*t*s))
  rw [dist_eq_norm, dist_eq_norm, square_eq, square_eq, hsNorm, square_eq,
    ← (squares z).tsum_mul_left, ← (squares _).tsum_add hs]
  refine (squares _).tsum_le_tsum (fun k => ?_) ((squares _).add hs)
  rw [residual ht x y h s, residual ht x y h S]
  split_ifs with hs' hS hS
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  · have he := zero_lt_one.trans_le (energy_ge k)
    have hxy : x k = (factor t k : ℂ) * z k := by
      rw [h, show z k = (factor (0-16) k : ℂ) * y k by
        simp only [z, project_apply, multiplier, if_pos hS], ← mul_assoc,
        ← Complex.ofReal_mul, ← factor_add, show t + (0 - 16) = t - 16 by ring]
    rw [hxy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_pos _ _).le,
      mul_pow, factor, Real.sq_sqrt (Real.rpow_nonneg he.le _), norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [show -2*t*s = (2*s)*(-t) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (le_of_not_ge hs') (neg_nonpos.mpr ht)
  · exact le_add_of_nonneg_right (by positivity)

theorem tail_limit (h : Compatible t x y) (s : ℝ) :
    Tendsto (fun n : ℕ => dist x (project (s+n) ht y)^2) atTop (𝓝 0) := by
  simp_rw [dist_eq_norm, square_eq]
  have hlim : Tendsto (fun n : ℕ => Real.exp (2*(s+n))) atTop atTop := by
    exact Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_left _ s
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  rw [show (0 : ℝ) = ∑' _ : Mode, (0 : ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence (squares x) ?_ ?_
  · intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (eventually_ge_atTop (energy k))] with n hn
    simp [residual ht x y h, hn]
  · filter_upwards with n
    intro k
    rw [residual ht x y h, Real.norm_of_nonneg (sq_nonneg _)]
    split_ifs
    · simp
    · exact le_rfl

/-- The terminal and comparison point Hilbert--Schmidt estimate in log
radius, with the harmless constant 1 absorbed for s ≥ 1. -/
def HS (C ξ N : ℝ) (y : Fourier) : Prop :=
  ∀ s : ℝ, 1 ≤ s → hsNorm s y ^ 2 ≤ C * (Real.exp (3*ξ*N) + s)

def shell (t α ξ : ℝ) (N : ℝ) (j : ℕ) :=
  Real.exp (-(2*t*α)*N) * Real.exp (-2*t)^j *
    (Real.exp (3*ξ*N) + 1 + α*N + j)

def endpoint (C t α ξ N : ℝ) := C * ∑' j, shell t α ξ N j

theorem shell_summable {α ξ N : ℝ} (ht' : 0 < t) : Summable (shell t α ξ N) := by
  have hh := (shell_series (Real.exp_pos (-2*t)).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (Real.exp (3*ξ*N) + 1 + α*N) 1).1
  unfold shell
  simpa only [one_mul, mul_assoc] using hh.mul_left (Real.exp (-(2*t*α)*N))

private theorem shell_step {C α ξ N : ℝ} (j : ℕ) {z : ℝ}
    (h : z ≤ C * (Real.exp (3*ξ*N) + (α*N + ((j+1 : ℕ) : ℝ)))) :
    Real.exp (-2*t*(α*N+j)) * z ≤ C * shell t α ξ N j := by
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  have he : Real.exp (-(2*t*α)*N) * Real.exp (-2*t)^j =
      Real.exp (-2*t*(α*N+j)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [shell, he, Nat.cast_succ]
  ring

theorem endpoint_bound {C α ξ N : ℝ} (ht' : 0 < t) (hα : 1 ≤ α*N)
    (hx : Compatible t x y) (hy : HS C ξ N y) :
    dist x (project (α*N) ht y)^2 ≤ endpoint C t α ξ N := by
  let s : ℕ → ℝ := fun j => α*N + (j : ℝ)
  let D : ℕ → ℝ := fun j => dist x (project (s j) ht y)^2
  have step (j : ℕ) : D j ≤ D (j+1) + C * shell t α ξ N j := by
    have hh := hy (s (j+1)) (hα.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    have hh' := shell_step (t := t) (C := C) (α := α) (ξ := ξ) (N := N) j hh
    exact (single_band ht x y hx (s j) (s (j+1))).trans (add_le_add le_rfl hh')
  have hs (m : ℕ) : D 0 ≤ D m + C * ∑ j ∈ Finset.range m, shell t α ξ N j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [step m, ih]
  have hlim : Tendsto D atTop (𝓝 0) := tail_limit ht x y hx (α*N)
  have hl := hlim.add ((shell_summable (α := α) (ξ := ξ) (N := N) ht').hasSum.tendsto_sum_nat.const_mul C)
  rw [zero_add] at hl
  have hh := ge_of_tendsto hl (Filter.Eventually.of_forall hs)
  simpa only [D, s, Nat.cast_zero, add_zero, endpoint] using hh

private theorem scale_nat (j : ℕ) : ((2^j : ℕ) : ℝ) = scale j := by
  simp [scale]

private theorem scale_ge (j : ℕ) : (j : ℝ) ≤ scale j := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    have hh : 1 ≤ scale j := by simpa [scale] using scale_mono (Nat.zero_le j)
    rw [scale_succ, Nat.cast_succ]
    linarith

private theorem scaleNat_limit : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  change j ≤ 2^j
  have hh := scale_ge j
  rw [← scale_nat] at hh
  exact_mod_cast hh

theorem endpoint_limit {α ξ : ℝ} (C : ℝ) (ht' : 0 < t) (ha : 0 < α)
    (hb : 3*ξ < 2*t*α) :
    Tendsto (fun j => endpoint C t α ξ (scale j)) atTop (𝓝 0) := by
  have hh := terminal_shell_limit (by positivity : 0 < 2*t*α) hb
    (Real.exp_pos (-2*t)).le (Real.exp_lt_one_iff.mpr (by linarith)) α
  have hh' : Tendsto (fun n : ℕ => endpoint C t α ξ n) atTop (𝓝 0) := by
    have he := hh.const_mul C
    rw [mul_zero] at he
    exact he
  simpa only [Function.comp_def, scale_nat] using hh'.comp scaleNat_limit

def bad (α ξ : ℝ) (j : ℕ) (y : Fourier) : Prop :=
  2 * Real.exp (2*ξ*scale j) < hsNorm (α * scale (j+1)) y

theorem finite_tail {C α ξ : ℝ} (hC : 4 ≤ C)
    (hb : 0 < 2*t*α - 4*ξ) (hx : Compatible t x y)
    {n m : ℕ} (hm : n ≤ m) (hgood : ∀ j ∈ Finset.Ico n m, ¬bad α ξ j y) :
    dist x (project (α*scale n) ht y)^2 ≤ dist x (project (α*scale m) ht y)^2 +
      ∑ j ∈ Finset.Ico n m, C * Real.exp (-(2*t*α - 4*ξ)*j) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h : hsNorm (α*scale (m+1)) y ≤ 2 * Real.exp (2*ξ*scale m) :=
      le_of_not_gt (hgood m (Finset.mem_Ico.mpr ⟨hm,Nat.lt_succ_self _⟩))
    have hh := single_band ht x y hx (α*scale m) (α*scale (m+1))
    have he : Real.exp (-2*t*(α*scale m)) * hsNorm (α*scale (m+1)) y ^ 2 ≤
        C * Real.exp (-(2*t*α - 4*ξ)*m) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (Real.exp_pos _).le).trans ?_
      calc
        _ = 4 * Real.exp (-(2*t*α - 4*ξ)*scale m) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _),
            mul_assoc, ← Real.exp_add]
          norm_num
          ring
        _ ≤ _ := mul_le_mul hC (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (scale_ge m) (neg_nonpos.mpr hb.le)))
          (Real.exp_pos _).le (by linarith)
    have hprev := ih (fun j hj => hgood j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self _)⟩))
    rw [Finset.sum_Ico_succ_top hm]
    linarith only [hh,he,hprev]

private theorem raw_threshold {α ξ : ℝ} (C : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, C * (Real.exp (3*ξ*scale j) + α*scale (j+1)) ≤
      Real.exp (2*ξ*scale j)^2 := by
  have hlin : Tendsto (fun j => scale j * Real.exp (-(4*ξ) * scale j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (4*ξ) (by positivity)).comp scale_tendsto
  have hh := ((scale_exp_tendsto hξ).add (hlin.const_mul (2*α))).const_mul C
  simp only [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have h := mul_le_mul_of_nonneg_right (le_of_lt hj) (Real.exp_pos (4*ξ*scale j)).le
  rw [scale_succ, ← Real.exp_nat_mul]
  have h₁ : Real.exp (-ξ*scale j) * Real.exp (4*ξ*scale j) =
      Real.exp (3*ξ*scale j) := by rw [← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp (-(4*ξ)*scale j) * Real.exp (4*ξ*scale j) = 1 := by
    rw [← Real.exp_add, show -(4*ξ)*scale j + 4*ξ*scale j = 0 by ring, Real.exp_zero]
  rw [mul_assoc, add_mul, h₁, mul_assoc (2*α), mul_assoc (scale j), h₂, one_mul] at h
  convert h using 1
  · ring
  · push_cast
    congr 1
    ring

variable {X : Type*} [MetricSpace X]

theorem band_bad_bound (e : X ≃ₜ Law) (hBL : BLControl e)
    {α ξ a c C : ℝ} (ha : 0 < a) (hα : 0 < α) (hξ : 0 < ξ)
    (hc : 32*α+a ≤ c) (hC : 0 ≤ C) :
    ∀ᶠ j in atTop, ∀ μ ν : Law, dist (e.symm μ) (e.symm ν) ≤ C * Real.exp (-c*scale j) →
      (ν : Measure Fourier).real {y | ¬HS C ξ (scale j) y} ≤ C * Real.exp (-a*scale j) →
      (μ : Measure Fourier).real {y | bad α ξ j y} ≤ (2*C) * Real.exp (-a*j) := by
  have ha' := (scale_tendsto.const_mul_atTop hα).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [raw_threshold (α := α) C hξ, ha'] with j hj hj'
  intro μ ν hd hν
  let s := α * scale (j+1)
  have hs : 1 ≤ s := hj'.trans (mul_le_mul_of_nonneg_left (scale_mono (Nat.le_succ j)) hα.le)
  have hK : 1 ≤ Real.exp (16*s) := Real.one_le_exp_iff.mpr (by linarith)
  have hh : (ν : Measure Fourier).real {y | Real.exp (2*ξ*scale j) < hsNorm s y} ≤
      C * Real.exp (-a*scale j) := by
    refine le_trans (measureReal_mono ?_) hν
    intro y hy hy'
    have h := (hy' s hs).trans hj
    exact (not_le_of_gt hy) ((sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp h)
  have hcomp (f : Fourier → ℝ) (hf : Continuous f) (hb : ∀ z, |f z| ≤ 1)
      (hl : ∀ x y, |f x - f y| ≤ Real.exp (16*s) * dist x y) :
      (∫ x, f x ∂(μ : Measure Fourier)) - (∫ x, f x ∂(ν : Measure Fourier)) ≤
        C * Real.exp (-a*scale j) := by
    have hu := hBL.scaled (e.symm μ) (e.symm ν) hK hf (fun z => (hb z).trans hK) hl
    simp only [Homeomorph.apply_symm_apply] at hu
    refine (le_of_abs_le hu).trans ((mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_)
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    unfold s
    rw [scale_succ]
    linarith only [mul_le_mul_of_nonneg_right hc (scale_pos j).le]
  have hpos : 1 ≤ Real.exp (2*ξ*scale j) :=
    Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity)
  have hbad := bandprob_of_test_comparison (A := hsNorm s)
    (project_cont s (le_refl 0)).norm hpos (hsNorm_lip s) hcomp
  refine hbad.trans ((add_le_add hh le_rfl).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (scale_ge j) (neg_nonpos.mpr ha.le))) (by positivity)

end Bands
open Bands

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X : Type*} [MetricSpace X]

/-- Only finite-cutoff inputs. `last z` is the exponent of the last dyadic scale.
The quantitative compatibility `lp` allows a constant in the change of law metric. -/
structure BandEstimates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (e : X ≃ₜ Law) (u t : ℝ) where
  realization : Realization φ W t
  BL : BLControl e
  lp : ∃ L : ℝ, 0 < L ∧ ∀ μ ν : Law, dist (e.symm μ) (e.symm ν) ≤
    L * levyProkhorovDist (μ : Measure Fourier) (ν : Measure Fourier)
  α : ℝ
  ξ : ℝ
  a : ℝ
  c : ℝ
  C : ℝ
  alpha_pos : 0 < α
  xi_pos : 0 < ξ
  rate_pos : 0 < a
  constant : 2 ≤ C
  margin : 4*ξ < 2*t*α
  cost : 32*α + a ≤ c
  last : Cutoff × ℝ → ℕ
  diverges : ∀ m : ℝ, Tendsto last (window φ W u (𝓝 m)) atTop
  terminal : ∀ m : ℝ, Tendsto (fun z : Cutoff × ℝ =>
    (P : Measure Ω).real {ω | ¬HS C ξ (scale (last z)) (kernel φ W z.1 z.2 ω)})
      (window φ W u (𝓝 m)) (𝓝 0)
  comparison : ∀ m : ℝ, ∀ᶠ n in atTop, ∀ᶠ z in window φ W u (𝓝 m),
    ∀ j ∈ Finset.Ico n (last z), ∃ ν : Law,
      dist (e.symm (actual φ W z)) (e.symm ν) ≤ C * Real.exp (-c*scale j) ∧
      (ν : Measure Fourier).real {y | ¬HS C ξ (scale j) y} ≤ C * Real.exp (-a*scale j)

namespace BandEstimates

variable {φ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {e : X ≃ₜ Law} {u t : ℝ} (b : BandEstimates φ W e u t)

private theorem compat (z : Cutoff × ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), Compatible t (b.realization.sample z ω) (kernel φ W z.1 z.2 ω) := by
  filter_upwards [b.realization.coeff z] with ω hω
  intro k
  rw [hω, kernel, kernel16_apply, ← mul_assoc, ← Complex.ofReal_mul, ← factor_add,
    sub_add_cancel]

private def exceptional (z : Cutoff × ℝ) : Set Ω :=
  {ω | ¬HS b.C b.ξ (scale (b.last z)) (kernel φ W z.1 z.2 ω)} ∪
  {ω | ¬Compatible t (b.realization.sample z ω) (kernel φ W z.1 z.2 ω)}

private theorem rare (m : ℝ) :
    Tendsto (fun z => (P : Measure Ω).real (b.exceptional z)) (window φ W u (𝓝 m)) (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun z => ?_) (b.terminal m)
  have he := ae_iff.mp (b.compat z)
  unfold exceptional
  refine (measureReal_union_le _ _).trans ?_
  rw [Measure.real, Measure.real, he, ENNReal.toReal_zero, add_zero]

private def event (z : Cutoff × ℝ) (j : ℕ) : Set Ω :=
  {ω | bad b.α b.ξ j (kernel φ W z.1 z.2 ω)}

private theorem event_prob (m : ℝ) :
    ∀ᶠ n in atTop, ∀ᶠ z in window φ W u (𝓝 m),
      ∀ j ∈ Finset.Ico n (b.last z),
        (P : Measure Ω).real (b.event z j) ≤ (2*b.C) * Real.exp (-b.a*j) := by
  have hh := band_bad_bound e b.BL b.rate_pos b.alpha_pos b.xi_pos b.cost
    (by linarith [b.constant] : 0 ≤ b.C)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hh
  filter_upwards [b.comparison m, eventually_ge_atTop k] with n hn hn'
  filter_upwards [hn] with z hz
  intro j hj
  obtain ⟨ν,hd,hν⟩ := hz j hj
  have h := hk j (hn'.trans (Finset.mem_Ico.mp hj).1) (actual φ W z) ν hd hν
  have hme : MeasurableSet {y | bad b.α b.ξ j y} :=
    measurableSet_lt measurable_const (project_cont _ (le_refl 0)).norm.measurable
  rw [actual, physicalLaw, ProbabilityMeasure.toMeasure_map, Measure.real,
    Measure.map_apply (kernel_measurable φ W _ _) hme] at h
  exact h

private theorem LPtail (ht : 0 < t) (m : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ᶠ z in window φ W u (𝓝 m),
      levyProkhorovDist (b.realization.law z : Measure Fourier)
        ((P : Measure Ω).map (project (b.α*scale n) ht.le ∘ kernel φ W z.1 z.2)) ≤ δ := by
  let V := fun z => endpoint b.C t b.α b.ξ (scale (b.last z))
  have hv : Tendsto V (window φ W u (𝓝 m)) (𝓝 0) :=
    (endpoint_limit b.C ht b.alpha_pos (by linarith [b.margin,b.xi_pos])).comp (b.diverges m)
  have hc := b.constant
  have hh : ∀ᶠ z in window φ W u (𝓝 m), 1 ≤ b.α * scale (b.last z) :=
    (((scale_tendsto.comp (b.diverges m)).const_mul_atTop b.alpha_pos).eventually
      (eventually_ge_atTop (1 : ℝ)))
  refine projection_tail_of_bands (fun _ => (P : Measure Ω)) b.realization.sample
    (fun n z => project (b.α*scale n) ht.le ∘ kernel φ W z.1 z.2)
    b.realization.measurable (fun n z =>
      (project_cont _ _).measurable.comp (kernel_measurable φ W z.1 z.2))
    (fun n z => Finset.Ico n (b.last z)) b.event b.exceptional V hv (b.rare m)
    b.rate_pos (sub_pos.mpr b.margin) (show 0 ≤ 2*b.C by linarith) ?_
  filter_upwards [b.event_prob m] with n hn
  filter_upwards [hn, hh, (b.diverges m).eventually (eventually_ge_atTop n)] with z hz hz' hlast
  refine ⟨fun _ h => (Finset.mem_Ico.mp h).1, hz, ?_⟩
  intro ω hω hgood
  have hterm : HS b.C b.ξ (scale (b.last z)) (kernel φ W z.1 z.2 ω) :=
    Classical.byContradiction fun he => hω (Or.inl he)
  have hx : Compatible t (b.realization.sample z ω) (kernel φ W z.1 z.2 ω) :=
    Classical.byContradiction fun he => hω (Or.inr he)
  exact (finite_tail ht.le _ _ (by linarith : 4 ≤ 2*b.C) (sub_pos.mpr b.margin)
    hx hlast hgood).trans (add_le_add (endpoint_bound ht.le _ _ ht hz' hx hterm) le_rfl)

/-- Produce the finite-cutoff input to `critical_window`. -/
def fourierTails (ht : 0 < t) (_ht' : t < 16) : FourierTails φ W e u t where
  realization := b.realization
  projection n μ := μ.map (project_cont (b.α * scale n) ht.le).measurable.aemeasurable
  continuous n := ProbabilityMeasure.continuous_map (project_cont _ _)
  tail m δ hδ := by
    obtain ⟨L,hL,hLP⟩ := b.lp
    obtain ⟨n,hn⟩ := b.LPtail ht m (δ / L) (by positivity)
    refine ⟨n, ?_⟩
    filter_upwards [hn] with z hz
    refine (hLP _ _).trans ?_
    rw [ProbabilityMeasure.toMeasure_map, actual, physicalLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (project_cont _ _).measurable (kernel_measurable φ W _ _)]
    exact (mul_le_mul_of_nonneg_left hz hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

end BandEstimates

end Critical
