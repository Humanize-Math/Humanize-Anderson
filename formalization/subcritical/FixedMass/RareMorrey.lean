import FixedMass.ScreeningCorrectionKernelDecay
import FixedMass.PhysicalJumpRate
import FixedMass.PhysicalInverseLocalEnergy

/-! The local lower bound and geometric iteration in v9, §7.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 650000 in
theorem norm_inner_kernel_le_of_supported {K : UnitTorus × UnitTorus → ℂ}
    (hK : Measurable K) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, ‖K z‖ ≤ B)
    {E : Set UnitTorus} (hE : MeasurableSet E) (u : UnitTorusL2)
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → u x = 0) :
    let T : UnitTorusOperator := boundedIntegralKernelOperator hK hB₀ hB
    ‖⟪u,T u⟫_ℂ‖ ≤ B * (volume : Measure UnitTorus).real E * ‖u‖ ^ 2 := by
  intro T
  let μ : Measure UnitTorus := volume
  let D := E ×ˢ E
  let K' := D.indicator K
  have hD : MeasurableSet D := hE.prod hE
  have hK' : Measurable K' := hK.indicator hD
  have hB' (z : UnitTorus × UnitTorus) : ‖K' z‖ ≤ B := by
    by_cases hz : z ∈ D <;> simp [K', hz, hB z, hB₀]
  let A : UnitTorusOperator := boundedIntegralKernelOperator hK' hB₀ hB'
  have hEq : ⟪u, T u⟫_ℂ = ⟪u, A u⟫_ℂ := by
    rw [show ⟪u, T u⟫_ℂ = _ from boundedIntegralKernelOperator_inner hK hB₀ hB u u,
      show ⟪u,A u⟫_ℂ = _ from boundedIntegralKernelOperator_inner hK' hB₀ hB' u u]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hu] with z h₁ h₂
    by_cases hx : z.1 ∈ E
    · by_cases hy : z.2 ∈ E
      · have hz : z ∈ D := ⟨hx, hy⟩
        rw [show K' z = K z from indicator_of_mem hz _]
      · simp [show u z.2 = 0 from h₂ hy]
    · simp [show u z.1 = 0 from h₁ hx]
  have hI : Integrable (fun z ↦ ‖K' z‖ ^ 2) (μ.prod μ) := by
    apply (integrable_const (B ^ 2)).mono'
      (hK'.norm.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB' z) 2
  have hNorm : ‖A‖ ≤ B * μ.real E := by
    refine (boundedIntegralKernelOperator_hilbertSchmidt_bound hK' hB₀ hB').trans ?_
    have hPoint (z : UnitTorus × UnitTorus) : ‖K' z‖ ^ 2 ≤ D.indicator (fun _ ↦ B ^ 2) z := by
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB' z) 2
      · simp [K', hz]
    refine (Real.sqrt_le_sqrt (integral_mono hI ((integrable_const _).indicator hD) hPoint)).trans_eq ?_
    rw [integral_indicator_const _ hD, smul_eq_mul]
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← pow_two, ← mul_pow,
      Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg hB₀), mul_comm]
    rfl
  rw [hEq]
  calc
    _ ≤ ‖u‖ * ‖A u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * ((B * μ.real E) * ‖u‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem exists_local_bare_gap_of_earlier_screened_gap {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {r δ : ℝ}
      (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (U W : ScreeningPotentialSection Ω) (p : Ω) (E : Set UnitTorus), MeasurableSet E →
      (∀ x, W.value (p, x) ≤ U.value (p, x)) →
      (∀ u : UnitTorusDomain, δ * r⁻¹ ^ 2 * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m (r ^ 2) hm (sq_pos_of_pos hr) (U.operator p) u⟫_ℂ).re) →
      B / r ^ 6 * (volume : Measure UnitTorus).real E ≤ δ * r⁻¹ ^ 2 / 2 →
      ∀ u : UnitTorusDomain,
        (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → (u : UnitTorusL2) x = 0) →
        δ * r⁻¹ ^ 2 / 2 * ‖(u : UnitTorusL2)‖ ^ 2 ≤
          (⟪(u : UnitTorusL2), boundedPerturbedDomainOperator m (-W.operator p) u⟫_ℂ).re := by
  obtain ⟨B, hB, hPoint⟩ := exists_freeCorrectionKernel_pointwise_bounds hm
  refine ⟨B, hB, ?_⟩
  intro Ω _ r δ hr hr₁ hStep U W p E hE hMono hGap hVol u hu
  let τ := r ^ 2
  let hτ : 0 < τ := sq_pos_of_pos hr
  let L := freeCorrection m τ hm hτ
  let K := freeCorrectionKernel m τ
  let v : UnitTorusL2 := u
  have hK (z : UnitTorus × UnitTorus) : ‖K z‖ ≤ B / r ^ 6 := by
    rw [show K z = K (z.1 - z.2, 0) from freeCorrectionKernel_sub m τ z.1 z.2]
    exact (hPoint hr hr₁ hStep (z.1 - z.2)).1
  have hEq : L = boundedIntegralKernelOperator (measurable_freeCorrectionKernel hm hτ)
      (div_nonneg hB (pow_nonneg hr.le _)) hK := by
    change freeCorrection m τ hm hτ = _
    rw [freeCorrection_eq_integralKernel hm hτ]
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (boundedIntegralKernelOperator_coe _ _ _ f).trans (boundedIntegralKernelOperator_coe _ _ _ f).symm
  have hL : (⟪v,L v⟫_ℂ).re ≤ δ * r⁻¹ ^ 2 / 2 * ‖v‖ ^ 2 := by
    rw [hEq]
    exact (Complex.re_le_norm _).trans ((norm_inner_kernel_le_of_supported
      (measurable_freeCorrectionKernel hm hτ) (div_nonneg hB (pow_nonneg hr.le _)) hK hE v hu).trans
      (mul_le_mul_of_nonneg_right hVol (sq_nonneg _)))
  have hPotential (S : ScreeningPotentialSection Ω) : Integrable (fun x ↦ S.value (p, x) * ‖v x‖ ^ 2) := by
    have hS : Measurable (fun x ↦ S.value (p, x)) :=
      S.measurable_value.comp (measurable_const.prodMk measurable_id)
    have hV := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
    refine (hV.const_mul S.bound).mono' (hS.aestronglyMeasurable.mul hV.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (S.abs_le_bound (p, x)) (sq_nonneg _)
  have hUW : (⟪v, W.operator p v⟫_ℂ).re ≤ (⟪v, U.operator p v⟫_ℂ).re := by
    rw [W.re_inner_operator, U.re_inner_operator]
    exact integral_mono (hPotential W) (hPotential U) fun x ↦
      mul_le_mul_of_nonneg_right (hMono x) (sq_nonneg _)
  have hg := hGap u
  change δ * r⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ (⟪v, bareDomainOperator m u + L v - U.operator p v⟫_ℂ).re at hg
  change _ ≤ (⟪v, bareDomainOperator m u + (-(W.operator p v))⟫_ℂ).re
  simp only [inner_add_right, inner_sub_right, inner_neg_right, Complex.add_re, Complex.sub_re, Complex.neg_re] at hg ⊢
  linarith only [hg, hL, hUW]

theorem dyadic_local_mass_decay {ρ q C M : ℝ} (hρ : 0 ≤ ρ) (hGap : ρ < q) (hq : (1 / 16 : ℝ) ≤ q)
    (hC : 0 ≤ C) (hAbsorb : C ≤ (q - ρ) * M)
    (a : ℕ → ℝ) (ha : a 0 ≤ M) (hStep : ∀ j, a (j + 1) ≤ ρ * a j + C * (1 / 16 : ℝ) ^ j) :
    ∀ j, a j ≤ M * q ^ j := by
  intro j
  induction j with
  | zero => simpa only [pow_zero, mul_one] using ha
  | succ j ih =>
    have hPow : (1 / 16 : ℝ) ^ j ≤ q ^ j := pow_le_pow_left₀ (by norm_num) hq j
    calc
      _ ≤ ρ * a j + C * (1 / 16 : ℝ) ^ j := hStep j
      _ ≤ ρ * (M * q ^ j) + C * q ^ j :=
        add_le_add (mul_le_mul_of_nonneg_left ih hρ) (mul_le_mul_of_nonneg_left hPow hC)
      _ ≤ ρ * (M * q ^ j) + ((q - ρ) * M) * q ^ j :=
        add_le_add_left (mul_le_mul_of_nonneg_right hAbsorb (pow_nonneg (hρ.trans hGap.le) _)) _
      _ = _ := by rw [pow_succ]; ring

theorem physical_local_mass_cutoff_bound {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (W : ScreeningPotentialSection Ω) (sample : Ω)
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x ↦ χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (hCap : ∀ x, ‖χ x‖ ≤ 1)
    (d : C(UnitTorus, ℝ)) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hJet : ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ K * Real.sqrt (d x))
    (u : UnitTorusDomain) (f : UnitTorusL2)
    (hSolve : boundedPerturbedDomainOperator m (-W.operator sample) u = f)
    (hLocalGap : let v := unitDomainCutoff χ hχ u;
      c * ‖(v : UnitTorusL2)‖ ^ 2 ≤
      (⟪(v : UnitTorusL2), boundedPerturbedDomainOperator m (-W.operator sample) v⟫_ℂ).re) :
    c / 2 * ‖torusMultiplication χ (u : UnitTorusL2)‖ ^ 2 ≤
      ‖f‖ ^ 2 / (2 * c) + 4 * K ^ 2 * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 := by
  let A := boundedPerturbedDomainOperator m (-W.operator sample)
  let V := W.operator sample
  let M := torusMultiplication χ
  let e := unitDomainCutoff χ hχ
  have he (v : UnitTorusDomain) : (e v : UnitTorusL2) = M (v : UnitTorusL2) := unitDomainCutoff_coe χ hχ v
  have hSym (v w : UnitTorusDomain) : ⟪A v,(w : UnitTorusL2)⟫_ℂ = ⟪(v : UnitTorusL2),A w⟫_ℂ := by
    change ⟪bareDomainOperator m v + -(V (v : UnitTorusL2)),(w : UnitTorusL2)⟫_ℂ =
      ⟪(v : UnitTorusL2),bareDomainOperator m w + -(V (w : UnitTorusL2))⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      bareDomainOperator_inner_symmetric m v w, W.operator_inner_symmetric sample]
  have hComm (v : UnitTorusL2) : (-V) (M v) = M ((-V) v) := by
    have h : V (M v) = M (V v) := by
      apply Lp.ext
      filter_upwards [W.operator_coe sample (M v), W.operator_coe sample v, torusMultiplication_coe χ (V v),
        torusMultiplication_coe χ v] with x h₁ h₂ h₃ h₄
      rw [h₁, h₃, h₄, h₂]
      ring
    simp only [ContinuousLinearMap.neg_apply, map_neg, h]
  have hID := re_shiftedForm_double_commutator A hSym M
    (fun x y ↦ (torusMultiplication_symmetric χ hReal x y).symm) e he u
  have hDefect := boundedPerturbedDomainOperator_cutoff_double_commutator m (-V) χ hχ hComm u
  dsimp only at hDefect
  rw [hDefect] at hID
  have hErr := bareDomainOperator_cutoff_double_commutator_error_le m χ hχ hReal d hK hJet u
  have hMf : ‖M f‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [torusMultiplication_coe χ f] with x hx
    rw [hx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hCap x)
  have hF : (⟪(e (e u) : UnitTorusL2), A u⟫_ℂ).re ≤ ‖M (u : UnitTorusL2)‖ * ‖f‖ := by
    rw [show A u = f from hSolve, he, ← torusMultiplication_symmetric χ hReal, he]
    exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left hMf (norm_nonneg _))
  have hYoung : ‖M (u : UnitTorusL2)‖ * ‖f‖ ≤ c / 2 * ‖M (u : UnitTorusL2)‖ ^ 2 + ‖f‖ ^ 2 / (2 * c) := by
    have h : (‖M (u : UnitTorusL2)‖ * ‖f‖ - c / 2 * ‖M (u : UnitTorusL2)‖ ^ 2) * (2 * c) ≤ ‖f‖ ^ 2 := by
      nlinarith only [sq_nonneg (c * ‖M (u : UnitTorusL2)‖ - ‖f‖)]
    have h' := (le_div_iff₀ (show 0 < 2 * c by positivity)).mpr h
    linarith only [h']
  change c * ‖(e u : UnitTorusL2)‖ ^ 2 ≤ (⟪(e u : UnitTorusL2), A (e u)⟫_ℂ).re at hLocalGap
  rw [hID, he] at hLocalGap
  dsimp only at hErr
  linarith only [hLocalGap, hErr, hF, hYoung]

private theorem unitCubeCutoff_re_mem_Icc (z : UnitTorus) (r a b : ℝ) (x : UnitTorus) :
    (unitCubeCutoff z r a b x).re ∈ Icc 0 1 := by
  change (∏ j : Fin 4, Real.smoothTransition ((b - unitCutoffGauge z r x j) / (b - a))) ∈ Icc 0 1
  exact ⟨Finset.prod_nonneg (fun _ _ ↦ Real.smoothTransition.nonneg _),
    Finset.prod_le_one (fun _ _ ↦ Real.smoothTransition.nonneg _) (fun _ _ ↦ Real.smoothTransition.le_one _)⟩

theorem exists_morrey_cutoff : ∃ J : ℝ, 0 ≤ J ∧ ∀ (z : UnitTorus) {r : ℝ}, 0 < r →
    ∃ (χ : C(UnitTorus, ℂ)) (d : C(UnitTorus, ℝ)),
      ContDiff ℝ ∞ (fun x ↦ χ (torusProjection4 1 x)) ∧ (∀ x, conj (χ x) = χ x) ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x ∈ unitGaugeCube z r 1, χ x = 1) ∧
      (∀ x ∉ unitGaugeCube z r 4, χ x = 0) ∧
      (∀ x, d x ∈ Icc 0 1) ∧ (∀ x ∉ unitGaugeCube z r 4 \ unitGaugeCube z r 1, d x = 0) ∧
      ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ (J / r) * Real.sqrt (d x) := by
  obtain ⟨B,hB,hDeriv⟩ := smoothTransition_deriv_uniform_bound
  let J := B * (2 * Real.pi * Real.sqrt 3) / (3 - 2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J, hJ, fun z r hr ↦ ?_⟩
  let χ := unitCubeCutoff z r 2 3
  let χᵢ := unitCubeCutoff z r 1 2
  let χₒ := unitCubeCutoff z r 3 4
  let d : C(UnitTorus, ℝ) := ⟨fun x ↦ ((χₒ x).re * (1 - (χᵢ x).re)) ^ 2,
    ((Complex.continuous_re.comp χₒ.continuous).mul
      (continuous_const.sub (Complex.continuous_re.comp χᵢ.continuous))).pow 2⟩
  have hd (x : UnitTorus) : d x ∈ Icc 0 1 := by
    have h₁ := unitCubeCutoff_re_mem_Icc z r 1 2 x
    have h₂ := unitCubeCutoff_re_mem_Icc z r 3 4 x
    refine ⟨sq_nonneg _, ?_⟩
    exact (pow_le_pow_left₀ (mul_nonneg h₂.1 (sub_nonneg.mpr h₁.2))
      (mul_le_one₀ h₂.2 (sub_nonneg.mpr h₁.2) (sub_le_self _ h₁.1)) 2).trans_eq (one_pow 2)
  have hOut {x : UnitTorus} {a : ℝ} (hx : x ∉ unitGaugeCube z r a) : ∃ j, a < unitCutoffGauge z r x j := by
    by_contra! h
    exact hx h
  refine ⟨χ, d, unitCubeCutoff_smooth z r 2 3, unitCubeCutoff_real z r 2 3, ?_, ?_, ?_, hd, ?_, ?_⟩
  · intro x
    have hx := unitCubeCutoff_re_mem_Icc z r 2 3 x
    rw [show χ x = ((χ x).re : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  · intro x hx
    exact unitCubeCutoff_one_of_mem z r (by norm_num) (fun j ↦ (hx j).trans (by norm_num))
  · intro x hx
    obtain ⟨j,hj⟩ := hOut hx
    exact unitCubeCutoff_zero_of_ge z r (by norm_num) (show 3 ≤ unitCutoffGauge z r x j by linarith)
  · intro x hx
    by_cases h : x ∈ unitGaugeCube z r 4
    · have h₁ : x ∈ unitGaugeCube z r 1 := by by_contra h₁; exact hx ⟨h,h₁⟩
      have hχᵢ : χᵢ x = 1 := unitCubeCutoff_one_of_mem z r (by norm_num) h₁
      simp [d, hχᵢ]
    · obtain ⟨j,hj⟩ := hOut h
      have hχₒ : χₒ x = 0 := unitCubeCutoff_zero_of_ge z r (by norm_num) hj.le
      simp [d, hχₒ]
  · intro j x
    by_cases hi : ∃ k, 2 ≤ unitCutoffGauge z r x k
    · obtain ⟨k,hk⟩ := hi
      by_cases ho : x ∈ unitGaugeCube z r 3
      · have ho' : χₒ x = 1 := unitCubeCutoff_one_of_mem z r (by norm_num) ho
        have hi' : χᵢ x = 0 := unitCubeCutoff_zero_of_ge z r (by norm_num) hk
        have hd₁ : d x = 1 := by simp [d, hi', ho']
        rw [hd₁, Real.sqrt_one, mul_one]
        exact norm_unitCubeCutoff_jet_le z hr (by norm_num) (by norm_num) hB hDeriv j x
      · obtain ⟨k,hk⟩ := hOut ho
        rw [unitCubeCutoff_jet_zero_of_gt z r (by norm_num) j k 0 x hk, norm_zero]
        positivity
    · push_neg at hi
      rw [unitCubeCutoff_jet_zero_of_lt z r (by norm_num) j 0 x hi, norm_zero]
      positivity

theorem unitGaugeCube_double_radius (z : UnitTorus) (r : ℝ) :
    unitGaugeCube z r 4 = unitGaugeCube z (2 * r) 1 := by
  ext x
  change (∀ j, unitCutoffGauge z r x j ≤ 4) ↔ (∀ j, unitCutoffGauge z (2 * r) x j ≤ 1)
  have hg (j : Fin 4) : unitCutoffGauge z (2 * r) x j = unitCutoffGauge z r x j / 4 := by
    rw [unitCutoffGauge_eq_sin_dist, unitCutoffGauge_eq_sin_dist]
    rw [mul_pow, div_div, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm (4 : ℝ) (r ^ 2)]
  simp_rw [hg, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul]

theorem local_mass_decay_step {a b inner annular outer forcing : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hSum : inner + annular = outer) (hLocal : a * inner ≤ b * annular + forcing) :
    inner ≤ b / (a + b) * outer + forcing / (a + b) := by
  rw [div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg ha hb)).mpr
  simp only [← hSum, mul_add]
  linarith only [hLocal, mul_comm inner a, mul_comm inner b]

def torusLocalMass (A : Set UnitTorus) (u : UnitTorusL2) : ℝ := ∫ x in A, ‖u x‖ ^ 2

private theorem torusLocalMass_union_diff {A B : Set UnitTorus} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (u : UnitTorusL2) :
    torusLocalMass A u + torusLocalMass (B \ A) u = torusLocalMass B u := by
  let F (x : UnitTorus) := ‖u x‖ ^ 2
  have hI : Integrable F := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hC : MeasurableSet (B \ A) := hB.diff hA
  simp only [torusLocalMass, ← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hC]
  rw [← integral_add (hI.indicator hA) (hI.indicator hC)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [F, hx, hAB hx]
  · by_cases hy : x ∈ B <;> simp [F, hx, hy]

set_option maxHeartbeats 850000 in
theorem exists_physical_local_gauge_mass_step : ∃ J : ℝ, 0 ≤ J ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (m : ℝ) (W : ScreeningPotentialSection Ω) (sample : Ω)
      (z : UnitTorus) {r c : ℝ}, 0 < r → 0 < c →
      (∀ w : UnitTorusDomain, (∀ᵐ x ∂(volume : Measure UnitTorus),
        x ∉ unitGaugeCube z r 4 → (w : UnitTorusL2) x = 0) →
        c * r⁻¹ ^ 2 * ‖(w : UnitTorusL2)‖ ^ 2 ≤
          (⟪(w : UnitTorusL2), boundedPerturbedDomainOperator m (-W.operator sample) w⟫_ℂ).re) →
      ∀ (u : UnitTorusDomain) (f : UnitTorusL2), boundedPerturbedDomainOperator m (-W.operator sample) u = f →
        torusLocalMass (unitGaugeCube z r 1) (u : UnitTorusL2) ≤
          (4 * J ^ 2) / (c / 2 + 4 * J ^ 2) * torusLocalMass (unitGaugeCube z (2 * r) 1) (u : UnitTorusL2) +
            (r ^ 4 * ‖f‖ ^ 2 / (2 * c)) / (c / 2 + 4 * J ^ 2) := by
  obtain ⟨J,hJ,hCut⟩ := exists_morrey_cutoff
  refine ⟨J,hJ,?_⟩
  intro Ω _ m W sample z r c hr hc hGap u f hSolve
  obtain ⟨χ,d,hχ,hReal,hCap,hCore,hOut,hd,hdOut,hJet⟩ := hCut z hr
  let A := unitGaugeCube z r 1
  let B := unitGaugeCube z r 4
  let v : UnitTorusL2 := u
  let M := torusMultiplication χ
  let C := dampingSquareRoot d
  have hA : MeasurableSet A := measurableSet_unitGaugeCube z r 1
  have hB : MeasurableSet B := measurableSet_unitGaugeCube z r 4
  have hAB : A ⊆ B := fun x hx j ↦ (hx j).trans (by norm_num)
  have hχMass : torusLocalMass A v ≤ ‖M v‖ ^ 2 := by
    rw [torusLocalMass, ← integral_indicator hA, ← complexL2_integral_norm_sq]
    have hF := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
    have hG := (Lp.memLp (M v)).integrable_norm_pow (p := 2) (by decide)
    refine integral_mono_ae (hF.indicator hA) hG ?_
    filter_upwards [torusMultiplication_coe χ v] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, hx, hCore x h, one_mul]
    · rw [indicator_of_not_mem h]
      exact sq_nonneg _
  have hdMass : ‖C v‖ ^ 2 ≤ torusLocalMass (B \ A) v := by
    rw [torusLocalMass, ← integral_indicator (hB.diff hA), ← complexL2_integral_norm_sq]
    have hF := (Lp.memLp (C v)).integrable_norm_pow (p := 2) (by decide)
    have hG := (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
    refine integral_mono_ae hF (hG.indicator (hB.diff hA)) ?_
    filter_upwards [dampingSquareRoot_coe d v] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hd x).1]
    by_cases h : x ∈ B \ A
    · rw [indicator_of_mem h]
      exact mul_le_of_le_one_left (sq_nonneg _) (hd x).2
    · rw [indicator_of_not_mem h, hdOut x h, zero_mul]
  have hLoc : c * r⁻¹ ^ 2 * ‖(unitDomainCutoff χ hχ u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(unitDomainCutoff χ hχ u : UnitTorusL2),
        boundedPerturbedDomainOperator m (-W.operator sample) (unitDomainCutoff χ hχ u)⟫_ℂ).re := by
    apply hGap
    rw [unitDomainCutoff_coe]
    filter_upwards [torusMultiplication_coe χ v] with x hx h
    change (M v) x = 0
    rw [hx, hOut x h, zero_mul]
  have hStep := physical_local_mass_cutoff_bound m W sample χ hχ hReal hCap d
    (mul_pos hc (sq_pos_of_pos (inv_pos.mpr hr))) (div_nonneg hJ hr.le) hJet u f hSolve hLoc
  have h := (mul_le_mul_of_nonneg_left hχMass (by positivity : 0 ≤ c * r⁻¹ ^ 2 / 2)).trans
    (hStep.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdMass (by positivity)) _))
  have hn := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have hScalar : (c / 2) * torusLocalMass A v ≤ 4 * J ^ 2 * torusLocalMass (B \ A) v +
      r ^ 4 * ‖f‖ ^ 2 / (2 * c) := by
    convert hn using 1 <;> field_simp [hr.ne', hc.ne'] <;> ring
  have hFinal := local_mass_decay_step (by positivity : 0 < c / 2) (by positivity : 0 ≤ 4 * J ^ 2)
    (torusLocalMass_union_diff hA hB hAB v) hScalar
  rwa [show B = unitGaugeCube z (2 * r) 1 from unitGaugeCube_double_radius z r] at hFinal

theorem exists_local_bare_gap_on_gauge {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ (R c : ℝ) (hR : 0 < R), 1 ≤ R ∧ 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (U W : ScreeningPotentialSection Ω) (p : Ω) (z : UnitTorus) {r : ℝ} (hr : 0 < r),
      R * r ≤ 1 → 2 * Real.pi * (R * r) ≤ 1 → (∀ x, W.value (p, x) ≤ U.value (p, x)) →
      (∀ u : UnitTorusDomain, δ * (R * r)⁻¹ ^ 2 * ‖(u : UnitTorusL2)‖ ^ 2 ≤
        (⟪(u : UnitTorusL2), screenedOperator m ((R * r) ^ 2) hm
          (sq_pos_of_pos (mul_pos hR hr)) (U.operator p) u⟫_ℂ).re) →
      ∀ u : UnitTorusDomain,
        (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ unitGaugeCube z r 4 → (u : UnitTorusL2) x = 0) →
        c * r⁻¹ ^ 2 * ‖(u : UnitTorusL2)‖ ^ 2 ≤
          (⟪(u : UnitTorusL2), boundedPerturbedDomainOperator m (-W.operator p) u⟫_ℂ).re := by
  obtain ⟨B,hB,hMain⟩ := exists_local_bare_gap_of_earlier_screened_gap hm
  let R := 1 + 32 * B / δ
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (by positivity) hδ.le)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let c := δ * R⁻¹ ^ 2 / 2
  refine ⟨R,c,hR₀,hR,by dsimp [c]; positivity,?_⟩
  intro Ω _ U W p z r hr hRr hSmall hMono hGap u hu
  let E := unitGaugeCube z r 4
  have hSub : E ⊆ Metric.closedBall z r := by
    have h := unitGaugeCube_subset_closedBall z hr (show (0 : ℝ) ≤ 4 by norm_num)
    have hS : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hS,
      mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hVol : (volume : Measure UnitTorus).real E ≤ (2 * r) ^ 4 := by
    have h := (measure_mono hSub).trans (unitTorus_volume_closedBall_le z hr.le)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ 4)] using h'
  have hRpow : R ≤ R ^ 4 := le_self_pow₀ hR (by decide : (4 : ℕ) ≠ 0)
  have hCoeff : 16 * B ≤ δ * R ^ 4 / 2 := by
    have h : 32 * B / δ ≤ R ^ 4 := (le_add_of_nonneg_left zero_le_one).trans hRpow
    have h' := (div_le_iff₀ hδ).mp h
    rw [mul_comm (R ^ 4) δ] at h'
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rwa [show 16 * B * 2 = 32 * B by ring]
  have hVol' : B / (R * r) ^ 6 * (volume : Measure UnitTorus).real E ≤ δ * (R * r)⁻¹ ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left hVol (by positivity)).trans ?_
    have hRr₀ : 0 < R * r := mul_pos hR₀ hr
    calc
      _ = (16 * B) * r ^ 4 / (R * r) ^ 6 := by ring
      _ ≤ (δ * R ^ 4 / 2) * r ^ 4 / (R * r) ^ 6 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hr.le _)) (pow_nonneg hRr₀.le _)
      _ = _ := by field_simp [hR₀.ne', hr.ne']; ring
  have h := hMain (mul_pos hR₀ hr) hRr hSmall U W p E (measurableSet_unitGaugeCube z r 4)
    hMono hGap hVol' u hu
  have hScale : c * r⁻¹ ^ 2 = δ * (R * r)⁻¹ ^ 2 / 2 := by
    rw [mul_inv_rev, mul_pow]
    dsimp only [c]
    ring
  simpa only [hScale] using h

end FixedMass
