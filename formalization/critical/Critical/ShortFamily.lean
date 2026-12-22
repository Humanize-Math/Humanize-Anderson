import Critical.TranslateFrame
import Critical.PhysicalProbe

/-!
# Compact families of quadratic tests in Section 13

A parametrized test has a common Fourier envelope at each fixed scale.
The envelope is used for continuity only. The order-sixteen estimate
is obtained by putting all derivatives on either the left or the right
factor of the tensor. This gives the exponent eighteen after rescaling.
-/

noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory Filter Topology ProbeCoefficients
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

/-- Uniform envelope constants may depend on the fixed scale w.
Only C enters the norm bound, and B enters the translation estimate. -/
structure Family (K : Type*) [TopologicalSpace K] (w C : ℝ) where
  f : K → UnitTorusL2
  wpos : 0 < w
  smooth : ∀ p, SmoothReal (f p)
  modes : ∀ k, Continuous (fun p => (torusOperatorFourierBasis 1).repr (f p) k)
  envelope : ∃ M : ℝ, 0 ≤ M ∧ ∀ p k,
    (1+frequency k)^22 * ‖(torusOperatorFourierBasis 1).repr (f p) k‖ ≤ M
  size : ∀ p, ‖f p‖^2 ≤ C
  moment : ∀ p, (∑' k : Grid 4,
    (1+frequency k)^16 * ‖(torusOperatorFourierBasis 1).repr (f p) k‖^2) ≤ C * w⁻¹ ^ 32
  B : ℝ
  Bpos : 0 ≤ B
  frame : ∀ p k, ‖(torusOperatorFourierBasis 1).repr (f p) k‖^2 ≤ B*w^4

namespace Family
variable {K : Type*} [TopologicalSpace K] {w C : ℝ} (d : Family K w C)
private abbrev basis := torusOperatorFourierBasis 1

/-- The translation estimate and the quadratic test use the very same vector. -/
def translates (p : K) : Translates :=
  Translates.ofFourier (d.f p) d.wpos (d.size p) d.Bpos (d.frame p)

private def lifted (p : K) (k : Grid 4) : ℂ :=
  (((1+frequency k)^22 : ℝ) : ℂ) * basis.repr (d.f p) k

private theorem freq (k : Grid 4) : 0 < 1 + frequency k :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm_lifted (p : K) (k : Grid 4) :
    ‖d.lifted p k‖ = (1+frequency k)^22 * ‖basis.repr (d.f p) k‖ := by
  rw [lifted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (freq _).le _)]

private theorem bounded (p : K) : FourierForm.Bounded (d.lifted p) := by
  obtain ⟨M,hM,h⟩ := d.envelope
  exact ⟨M,hM,fun k => by rw [d.norm_lifted]; exact h p k⟩

private theorem recover (p : K) (k : Grid 4) :
    basis.repr (d.f p) k = (damp k : ℂ) * d.lifted p k := by
  rw [lifted,← mul_assoc,← Complex.ofReal_mul,damp,inv_mul_cancel₀ (pow_pos (freq k) 22).ne',
    Complex.ofReal_one,one_mul]

private def coeff (p : K) (k : Mode) : ℂ :=
  conj (conj (d.lifted p k.1) * d.lifted p k.2 * (multiplier k : ℂ))

private theorem norm_coeff (p : K) (k : Mode) :
    ‖d.coeff p k‖ = ‖d.lifted p k.1‖ * ‖d.lifted p k.2‖ * multiplier k := by
  rw [coeff,Complex.norm_conj,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (multiplier_pos _).le]

private theorem uniform :
    ∃ a : Mode → ℝ, Summable a ∧ ∀ k p, ‖d.coeff p k‖ ≤ a k := by
  obtain ⟨M,hM,h⟩ := d.envelope
  refine ⟨_,summable_multiplier.mul_left (M*M),fun k p => ?_⟩
  rw [d.norm_coeff]
  refine mul_le_mul_of_nonneg_right ?_ (multiplier_pos _).le
  apply mul_le_mul _ _ (norm_nonneg _) hM
  · rw [norm_lifted]
    exact h p _
  · rw [norm_lifted]
    exact h p _

private def tensor (p : K) : Fourier :=
  ⟨d.coeff p,by
    obtain ⟨a,hs,h⟩ := d.uniform
    have hl : Memℓp (d.coeff p) 1 := memℓp_gen (by
      simpa using hs.of_nonneg_of_le (fun k => norm_nonneg (d.coeff p k)) (fun k => h k p))
    exact hl.of_exponent_ge (by norm_num)⟩

private theorem tensor_continuous : Continuous d.tensor := by
  classical
  obtain ⟨a,hs,h⟩ := d.uniform
  have he : d.tensor = fun p => ∑' k : Mode, (lp.single 2 k (d.coeff p k) : Fourier) := by
    funext p
    exact (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (d.tensor p)).tsum_eq.symm
  rw [he]
  refine continuous_tsum (fun k => ?_) hs (fun k p => ?_)
  · have hl (j : Grid 4) : Continuous (fun p => d.lifted p j) :=
      continuous_const.mul (d.modes j)
    exact (lp.isometry_single (E := fun _ : Mode => ℂ) (p := 2) k).continuous.comp
      (Complex.continuous_conj.comp (((Complex.continuous_conj.comp (hl k.1)).mul
        (hl k.2)).mul continuous_const))
  · rw [lp.norm_single (by norm_num)]
    exact h k p

private theorem tensor_eval (p : K) (R : UnitTorusOperator) :
    ⟪d.tensor p,kernel16 R⟫_ℂ = ⟪d.f p,R (d.f p)⟫_ℂ := by
  rw [lp.inner_eq_tsum,← FourierForm.val_operator (d.bounded p) (d.bounded p)
    (d.recover p) (d.recover p) R]
  refine tsum_congr fun k => ?_
  change kernel16 R k * conj (d.coeff p k) = _
  rw [coeff,starRingEnd_self_apply,mul_comm]

private def evaluate (y : Fourier) : Fourier →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ y).restrictScalars ℝ)

private theorem eval_lipschitz : LipschitzWith 1 evaluate := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(⟪x,z⟫_ℂ).re - (⟪y,z⟫_ℂ).re‖ ≤ _
  rw [← Complex.sub_re,← inner_sub_left,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem eval_norm (y : Fourier) : ‖evaluate y‖ ≤ ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(⟪y,z⟫_ℂ).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The normalized real quadratic test on H⁻¹⁶. -/
def test (p : K) : Test :=
  ⟨(w⁻¹ ^ 2 : ℝ) • evaluate (d.tensor p), d.f p, w⁻¹ ^ 2, d.smooth p,fun R => by
    change w⁻¹ ^ 2 * (⟪d.tensor p,kernel16 R⟫_ℂ).re = _
    rw [d.tensor_eval]⟩

theorem apply (p : K) (R : UnitTorusOperator) :
    (d.test p).val (kernel16 R) = (⟪d.f p,R (d.f p)⟫_ℂ).re / w^2 := by
  change w⁻¹ ^ 2 * (⟪d.tensor p,kernel16 R⟫_ℂ).re = _
  rw [d.tensor_eval,inv_pow,div_eq_mul_inv,mul_comm]

theorem eval_zero (p : K) (R : UnitTorusOperator) :
    (d.test p).val (kernel16 R) = (d.translates p).eval R 0 := by
  have he : torusTranslationIsometry (0 : UnitTorus) (d.f p) = d.f p := by
    apply Lp.ext
    simpa using torusTranslationIsometry_coe 0 (d.f p)
  rw [d.apply]
  change _ = (⟪torusTranslationIsometry (0 : UnitTorus) (d.f p),
    R (torusTranslationIsometry (0 : UnitTorus) (d.f p))⟫_ℂ).re / w^2
  rw [he]

theorem continuous : Continuous d.test :=
  (continuous_const.smul (eval_lipschitz.continuous.comp d.tensor_continuous)).subtype_mk _

theorem compact [CompactSpace K] : IsCompact (Set.range d.test) :=
  isCompact_range d.continuous

private def mass (p : K) (k : Grid 4) := ‖basis.repr (d.f p) k‖^2

private def weighted (p : K) (k : Grid 4) := (1+frequency k)^16 * d.mass p k

private theorem mass_sum (p : K) : Summable (d.mass p) := by
  simpa only [mass,ENNReal.toReal_ofNat,Real.rpow_two] using
    (lp.memℓp (basis.repr (d.f p))).summable (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)

private theorem mass_bound (p : K) : (∑' k, d.mass p k) ≤ C := by
  have he : ‖d.f p‖^2 = ∑' k, d.mass p k := by
    simpa [mass] using lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
      (basis.repr (d.f p))
  exact he.ge.trans (d.size p)

private theorem weighted_nonneg (p : K) (k : Grid 4) : 0 ≤ d.weighted p k :=
  mul_nonneg (pow_nonneg (freq _).le _) (sq_nonneg _)

private theorem weighted_sum (p : K) : Summable (d.weighted p) := by
  apply (((d.smooth p).2 16).mul_right ‖d.f p‖).of_nonneg_of_le (d.weighted_nonneg p)
  intro k
  have h : ‖basis.repr (d.f p) k‖ ≤ ‖d.f p‖ :=
    (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) _ _).trans_eq
      (basis.repr.norm_map (d.f p))
  rw [weighted,mass,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (freq k).le _) (norm_nonneg _))

private theorem coeff_sq (p : K) (k : Mode) : ‖d.coeff p k‖^2 ≤
    2^15 * (d.weighted p k.1 * d.mass p k.2 + d.mass p k.1 * d.weighted p k.2) := by
  have hh (i : Grid 4) : damp i * ‖d.lifted p i‖ = ‖basis.repr (d.f p) i‖ := by
    rw [d.recover p i,norm_mul,Complex.norm_real,Real.norm_of_nonneg (damp_pos _).le]
  have he : ‖d.coeff p k‖ = energy k ^ 8 * ‖basis.repr (d.f p) k.1‖ *
      ‖basis.repr (d.f p) k.2‖ := by
    rw [norm_coeff,multiplier,← hh,← hh]
    ring
  have ht : energy k ^ 16 ≤
      2^15 * ((1+frequency k.1)^16 + (1+frequency k.2)^16) := by
    have hu : energy k ≤ (1+frequency k.1) + (1+frequency k.2) := by unfold energy; linarith
    exact (pow_le_pow_left₀ (zero_le_one.trans (energy_ge k)) hu 16).trans
      (add_pow_le (freq _).le (freq _).le 16)
  rw [he,mul_pow,mul_pow,← pow_mul]
  change energy k ^ 16 * d.mass p k.1 * d.mass p k.2 ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ d.mass p k.1 from sq_nonneg _)) (show 0 ≤ d.mass p k.2 from sq_nonneg _)).trans_eq ?_
  unfold weighted
  ring

private theorem tensor_bound (p : K) : ‖d.tensor p‖ ≤ 512 * C * w⁻¹ ^ 16 := by
  have hC := (sq_nonneg _).trans (d.size p)
  have hw := d.wpos
  have hm := d.mass_sum p
  have ht := d.weighted_sum p
  have hp (k) : 0 ≤ d.mass p k := sq_nonneg _
  have hq := d.weighted_nonneg p
  have h₁ := ht.mul_of_nonneg hm hq hp
  have h₂ := hm.mul_of_nonneg ht hp hq
  have he : ‖d.tensor p‖^2 = ∑' k, ‖d.coeff p k‖^2 := by
    simpa [tensor] using lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
      (d.tensor p)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he]
  have hs := (h₁.add h₂).mul_left ((2:ℝ)^15)
  have hh : Summable (fun k => ‖d.coeff p k‖^2) :=
    hs.of_nonneg_of_le (fun _ => sq_nonneg _) (d.coeff_sq p)
  refine (hh.tsum_le_tsum (d.coeff_sq p) hs).trans ?_
  rw [(h₁.add h₂).tsum_mul_left,h₁.tsum_add h₂,← ht.tsum_mul_tsum hm h₁,← hm.tsum_mul_tsum ht h₂]
  have hb : (∑' k, d.weighted p k) ≤ C * w⁻¹ ^ 32 := d.moment p
  have hx := mul_le_mul hb (d.mass_bound p) (tsum_nonneg hp) (by positivity)
  have hy := mul_le_mul (d.mass_bound p) hb (tsum_nonneg hq) hC
  linarith only [hx,hy,mul_nonneg (sq_nonneg C) (show 0 ≤ w⁻¹ ^ 32 by positivity)]

theorem norm (p : K) : ‖(d.test p).val‖ ≤ 512 * C * w⁻¹ ^ 18 := by
  change ‖(w⁻¹ ^ 2 : ℝ) • evaluate (d.tensor p)‖ ≤ _
  refine (norm_smul_le (w⁻¹ ^ 2 : ℝ) (evaluate (d.tensor p))).trans ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((eval_norm _).trans (d.tensor_bound p))
    (sq_nonneg _)).trans_eq (by ring)


end Family
theorem norm_budget {b c : ℝ} (C : ℝ) (h : 18*b < c/2) :
    ∀ᶠ N : ℝ in atTop, 512*C*(Real.exp (-b*N))⁻¹ ^ 18 ≤ Real.exp (c*N/2) := by
  have ht : Tendsto (fun N : ℝ => Real.exp ((c/2-18*b)*N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))
  filter_upwards [ht.eventually (eventually_ge_atTop (512*C))] with N hN
  refine (mul_le_mul_of_nonneg_right hN
    (show 0 ≤ (Real.exp (-b*N))⁻¹ ^ 18 by positivity)).trans_eq ?_
  rw [← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  push_cast
  ring


end Critical.ShortTest
