import Critical.Bands

/-!
Section 15, fixed-cutoff membership. One route uses the fact that
the squared Hilbert--Schmidt norm inside a radius R grows at most linearly
in log R for each sample. The direct proof of `physicalRealization` uses
Bessel’s inequality and the summable lattice weight from PAM4D.
-/

noncomputable section

open MeasureTheory Filter Topology PAM4D FixedMass
open scoped ENNReal FixedMass ContinuousMap InnerProductSpace

namespace Critical
namespace Bands

private theorem membership_square_eq (x : Fourier) : ‖x‖^2 = ∑' k : Mode, ‖x k‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) x

section Physical

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- On an actual inverse the projection recovers the *unweighted* coefficients. -/
theorem project_kernel (s : ℝ) (R : UnitTorusOperator) (k : Mode) :
    project s (le_refl 0) (kernel16 R) k =
      if energy k ≤ Real.exp (2*s) then torusOperatorKernelCoeff R k.1 k.2 else 0 := by
  rw [project_apply, multiplier, kernel16_apply]
  split_ifs
  · rw [← mul_assoc, ← Complex.ofReal_mul, ← factor_add, sub_add_cancel]
    simp [factor]
  · simp

theorem hsNorm_kernel (s : ℝ) (R : UnitTorusOperator) :
    hsNorm s (kernel16 R)^2 =
      ∑' k : Mode, if energy k ≤ Real.exp (2*s) then
        ‖torusOperatorKernelCoeff R k.1 k.2‖^2 else 0 := by
  rw [hsNorm, membership_square_eq]
  refine tsum_congr fun k => ?_
  rw [project_kernel]
  split_ifs <;> simp

end Physical

/-- Sample-wise high-frequency counting estimate. -/
def LogGrowth (y : Fourier) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, hsNorm (n+1 : ℝ) y ^ 2 ≤ C * (2+n)

variable {t : ℝ}

private theorem membership_squares (x : Fourier) : Summable (fun k : Mode => ‖x k‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)

theorem increment (ht : 0 ≤ t) (s : ℝ) (y : Fourier) :
    dist (project s ht y) (project (s+1) ht y) ≤ Real.exp (-t*s) * hsNorm (s+1) y := by
  let z := project (s+1) (le_refl 0) y
  have he (k : Mode) (hk : energy k ≤ Real.exp (2*(s+1))) :
      project (s+1) ht y k = (factor t k : ℂ) * z k := by
    simp only [z, project_apply, multiplier, if_pos hk, ← mul_assoc, ← Complex.ofReal_mul,
      ← factor_add, show t + (0 - 16) = t - 16 by ring]
  have hpos : 0 ≤ hsNorm (s+1) y := norm_nonneg _
  rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_eq_norm, mul_pow, hsNorm,
    membership_square_eq, membership_square_eq, ← (membership_squares z).tsum_mul_left]
  refine (membership_squares _).tsum_le_tsum (fun k => ?_) ((membership_squares z).mul_left _)
  rw [lp.coeFn_sub, Pi.sub_apply]
  by_cases hk : energy k ≤ Real.exp (2*(s+1))
  · by_cases hk' : energy k ≤ Real.exp (2*s)
    · simp only [project_apply, multiplier, if_pos hk, if_pos hk', sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      positivity
    have hz : project s ht y k = 0 := by simp [project_apply, multiplier, hk']
    rw [hz, zero_sub, norm_neg, he k hk, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (factor_pos _ _).le, mul_pow, factor,
        Real.sq_sqrt (Real.rpow_nonneg (zero_lt_one.trans_le (energy_ge k)).le _)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ)*(-t*s) = (2*s)*(-t) by push_cast; ring,
        Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (le_of_not_ge hk') (neg_nonpos.mpr ht)
  · have hk' : ¬energy k ≤ Real.exp (2*s) := fun h =>
      hk (h.trans (Real.exp_le_exp.mpr (by linarith)))
    simp only [project_apply, multiplier, if_neg hk', if_neg hk, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem LogGrowth.cauchy {y : Fourier} (h : LogGrowth y) (ht : 0 < t) :
    CauchySeq (fun n : ℕ => project n ht.le y) := by
  obtain ⟨C,hC,hh⟩ := h
  have hs := (shell_series (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (1+2*C) C).1
  refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) hs
  rw [Nat.cast_succ, ← Real.exp_nat_mul, mul_comm (n : ℝ) (-t)]
  refine (increment ht.le n y).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  linarith [hh n, sq_nonneg (hsNorm (n+1) y - 1/2)]

def lift (ht : 0 < t) (y : Fourier) : Fourier :=
  limUnder atTop (fun n : ℕ => project n ht.le y)

private theorem coeff_continuous (k : Mode) : Continuous (fun x : Fourier => x k) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x-y) k

theorem lift_coeff (ht : 0 < t) {y : Fourier} (hy : LogGrowth y) (k : Mode) :
    lift ht y k = (factor (t-16) k : ℂ) * y k := by
  have h := (coeff_continuous k).tendsto (lift ht y) |>.comp (hy.cauchy ht).tendsto_limUnder
  have he : Tendsto (fun n : ℕ => Real.exp (2*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [he.eventually (eventually_ge_atTop (energy k))] with n hn
  simp [project_apply, multiplier, hn]

end Bands

open Bands

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def realizationOfLogGrowth {t : ℝ} (ht : 0 < t)
    (h : ∀ i c, ∀ᵐ ω ∂(P : Measure Ω), LogGrowth (kernel φ W i c ω)) :
    Realization φ W t := by
  let f := fun (z : Cutoff × ℝ) ω => Bands.lift ht (kernel φ W z.1 z.2 ω)
  have hf (z) : AEMeasurable (f z) (P : Measure Ω) := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (f := fun n ω => project n ht.le (kernel φ W z.1 z.2 ω))
      (fun n => ((project_cont n ht.le).measurable.comp
        (kernel_measurable φ W z.1 z.2)).aemeasurable) ?_
    filter_upwards [h z.1 z.2] with ω hω
    exact (hω.cauchy ht).tendsto_limUnder
  refine ⟨fun z => (hf z).mk (f z), fun z => (hf z).measurable_mk, ?_⟩
  intro z
  filter_upwards [h z.1 z.2, (hf z).ae_eq_mk] with ω hω heq
  intro k
  rw [← heq, show f z ω = Bands.lift ht (kernel φ W z.1 z.2 ω) by rfl,
    lift_coeff ht hω, kernel, kernel16_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← factor_add, sub_add_cancel]


section Actual

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- At each cutoff the resolvent is a bounded operator on the left of the
free resolvent. Its bound may depend on the sample. -/
theorem inverse_factors {strength ε counterterm : ℝ} {noise : C(UnitTorus, ℂ)}
    {R : UnitTorusOperator}
    (hR : IsDomainInverse (fixedMassOperator 1 strength ε counterterm noise) R) :
    ∃ B : UnitTorusOperator, ∀ f, R f = B (bareGreen 1 zero_lt_one f) := by
  let V : UnitTorusOperator := (counterterm : ℂ) • (1 : UnitTorusOperator) -
    torusScaledNoiseOperator (coupling strength ε : ℂ) noise
  refine ⟨1 - R.comp V, fun f => ?_⟩
  let g := bareGreen 1 zero_lt_one f
  have hG := bareGreen_isDomainInverse 1 zero_lt_one
  let u : UnitTorusDomain := ⟨g, hG.inDomain f⟩
  have h : fixedMassOperator 1 strength ε counterterm noise u = f + V g := by
    change bareDomainOperator 1 u + (counterterm : ℂ) • g -
      torusScaledNoiseOperator (coupling strength ε : ℂ) noise g = _
    rw [show bareDomainOperator 1 u = f from hG.apply_inverse f, add_sub_assoc]
    rfl
  have hh := hR.inverse_apply u
  rw [h, map_add] at hh
  exact eq_sub_of_add_eq hh

private theorem frequency_pos (l : Grid 4) : 0 < 1 + frequency l :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The extra Sobolev power gives strict summability in four dimensions. -/
theorem weighted_grid {t : ℝ} (ht : 0 < t) :
    Summable (fun l : Grid 4 => (1 + frequency l) ^ (-t-2)) := by
  obtain ⟨C,hC,h⟩ := normalized_period_lattice (n := 4) (s := 4+2*t) (by push_cast; linarith)
  have he : (∑' l : Grid 4, ENNReal.ofReal ((1+frequency l)^(-t-2))) < ∞ := by
    refine lt_of_le_of_lt ?_ hC
    simpa only [inv_one, one_pow, ENNReal.ofReal_one, one_mul, Pi.zero_apply, sub_zero,
      frequency, show -(4+2*t)/2 = -t-2 by ring] using h 1 le_rfl (0 : Coordinates 4)
  have hs := ENNReal.summable_toReal he.ne
  simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (frequency_pos _).le _)] using hs

theorem weighted_kernel_summable {t : ℝ} (ht : 0 < t) {R B : UnitTorusOperator}
    (hR : ∀ f, R f = B (bareGreen 1 zero_lt_one f)) :
    Summable (fun k : Mode =>
      ‖(factor t k : ℂ) * torusOperatorKernelCoeff R k.1 k.2‖^2) := by
  let F := fun l k : Grid 4 => ‖(factor t (k,l) : ℂ) * torusOperatorKernelCoeff R k l‖^2
  let G := fun l k : Grid 4 => ‖torusOperatorKernelCoeff B k l‖^2
  let w := fun l : Grid 4 => (1 + frequency l)^(-t-2)
  have hw (l) : 0 ≤ w l := Real.rpow_nonneg (frequency_pos l).le _
  have hb (l k) : F l k ≤ w l * G l k := by
    have hc : torusOperatorKernelCoeff R k l =
        (((1+frequency l : ℝ)⁻¹ : ℝ) : ℂ) * torusOperatorKernelCoeff B k l := by
      rw [torusOperatorKernelCoeff, hR, bareGreen_torusOperatorMode, map_smul,
        inner_smul_right]
      rfl
    have hk : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf := Real.rpow_le_rpow_of_nonpos (frequency_pos l)
      (show 1+frequency l ≤ energy (k,l) by simp only [energy]; linarith) (neg_nonpos.mpr ht.le)
    dsimp only [F,G,w]
    rw [hc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (factor_pos _ _).le,
      Real.norm_of_nonneg (inv_nonneg.mpr (frequency_pos l).le), mul_pow, mul_pow, factor,
      Real.sq_sqrt (Real.rpow_nonneg (zero_lt_one.trans_le (energy_ge _)).le _),
      sub_eq_add_neg, Real.rpow_add (frequency_pos l), Real.rpow_neg (frequency_pos l).le 2,
      Real.rpow_two, inv_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) (sq_nonneg _)
  have ho := torusOperatorMode_orthonormal 1
  have hg (l) : Summable (G l) := ho.inner_products_summable (B (torusOperatorMode 1 l))
  have hs (l) : Summable (F l) :=
    ((hg l).mul_left (w l)).of_nonneg_of_le (fun _ => sq_nonneg _) (hb l)
  have he (l) : ∑' k, G l k ≤ ‖B‖^2 := by
    refine (ho.tsum_inner_products_le (B (torusOperatorMode 1 l))).trans ?_
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [ho.norm_eq_one l, mul_one] using B.le_opNorm (torusOperatorMode 1 l)
  apply (Equiv.prodComm (Grid 4) (Grid 4)).summable_iff.mp
  change Summable (fun k : Mode => F k.1 k.2)
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨hs, ?_⟩
  apply ((weighted_grid ht).mul_right (‖B‖^2)).of_nonneg_of_le
  · exact fun _ => tsum_nonneg fun _ => sq_nonneg _
  · intro l
    refine ((hs l).tsum_le_tsum (hb l) ((hg l).mul_left _)).trans ?_
    rw [(hg l).tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (he l) (hw l)


/-- The order-t sample is constructed from the same weighted coefficients
as the order-16 sample. The bounded perturbation argument suffices for
membership, without needing any probabilistic spectral estimate. -/
theorem lift_actual {t : ℝ} (ht : 0 < t)
    {strength ε counterterm : ℝ} {noise : C(UnitTorus, ℂ)} {R : UnitTorusOperator}
    (hR : IsDomainInverse (fixedMassOperator 1 strength ε counterterm noise) R) :
    Tendsto (fun n : ℕ => project n ht.le (kernel16 R)) atTop
      (𝓝 (Bands.lift ht (kernel16 R))) ∧
    ∀ k : Mode, Bands.lift ht (kernel16 R) k =
      (factor t k : ℂ) * torusOperatorKernelCoeff R k.1 k.2 := by
  obtain ⟨B,hB⟩ := inverse_factors hR
  let f := fun k : Mode => (factor t k : ℂ) * torusOperatorKernelCoeff R k.1 k.2
  have hm : Memℓp f 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, f] using weighted_kernel_summable ht hB
  let x : Fourier := ⟨f,hm⟩
  have hx : Compatible t x (kernel16 R) := by
    intro k
    rw [kernel16_apply, ← mul_assoc, ← Complex.ofReal_mul, ← factor_add, sub_add_cancel]
  have hl := tail_limit ht.le x _ hx 0
  simp only [zero_add] at hl
  have hh : Tendsto (fun n : ℕ => project n ht.le (kernel16 R)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hl.eventually (gt_mem_nhds (show 0 < δ^2 by positivity))] with n hn
    rw [dist_comm, ← sq_lt_sq₀ dist_nonneg hδ.le]
    exact hn
  have he : Bands.lift ht (kernel16 R) = x := hh.limUnder_eq
  rw [he]
  exact ⟨hh, fun _ => rfl⟩

/-- A measurable version of the original inverse in each H⁻ᵗ for t > 0. -/
def physicalRealization {t : ℝ} (ht : 0 < t) : Realization φ W t := by
  let f := fun (z : Cutoff × ℝ) ω => Bands.lift ht (kernel φ W z.1 z.2 ω)
  have hf (z) : AEMeasurable (f z) (P : Measure Ω) := by
    refine aemeasurable_of_tendsto_metrizable_ae'
      (f := fun n ω => project n ht.le (kernel φ W z.1 z.2 ω))
      (fun n => ((project_cont n ht.le).measurable.comp
        (kernel_measurable φ W z.1 z.2)).aemeasurable) ?_
    filter_upwards [inverse_valid φ W z.1 z.2] with ω hω
    exact (lift_actual ht hω).1
  refine ⟨fun z => (hf z).mk (f z), fun z => (hf z).measurable_mk, ?_⟩
  intro z
  filter_upwards [inverse_valid φ W z.1 z.2, (hf z).ae_eq_mk] with ω hω heq
  intro k
  rw [← heq]
  exact (lift_actual ht hω).2 k

end Actual
end Critical

