import PAM4D.PeriodLiftCellBasis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Literal spacetime Fourier expansion of a weighted bounded periodic
kernel, with the time Fourier transform interchanged against the spatial
mode sum. -/

open Function MeasureTheory VectorFourier
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate SchwartzMap

noncomputable section

namespace PAM4D

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

def periodLiftCellFourierCoeff (L : ℝ) (F : ℝ × Coordinates n → ℂ) (k : Grid n) (t : ℝ) : ℂ :=
  (Real.sqrt (L⁻¹ ^ n) : ℂ) * ∫ x in periodCell L,
    conj (periodLiftCharacter (gridPoint (2*Real.pi/L) k) x) * F (t,x)

theorem periodLiftCellFourierCoeff_eq_repr (F : ℝ × Coordinates n → ℂ)
    (t : ℝ) (k : Grid n) (hF₂ : MemLp (fun x => F (t,x)) 2 (periodLiftCellMeasure L)) :
    periodLiftCellFourierCoeff L F k t =
      (periodLiftCellFourierBasis n L).repr (hF₂.toLp (fun x => F (t,x))) k := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, periodLiftCellFourierCoeff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [periodLiftCellFourierBasis_coe (L := L) k, hF₂.coeFn_toLp] with x hx hFX
  rw [hx, hFX, RCLike.inner_apply', map_mul, Complex.conj_ofReal, mul_assoc]

omit [Fact (0 < L)] in
private theorem periodLiftCellFourierCoeff_measurable {F : ℝ × Coordinates n → ℂ}
    (hF : Measurable F) (k : Grid n) :
    Measurable (periodLiftCellFourierCoeff L F k) := by
  have hC : Continuous (fun x => periodLiftCharacter (gridPoint (2*Real.pi/L) k) x) := by
    unfold periodLiftCharacter
    fun_prop
  have h' : Measurable (fun z : ℝ × Coordinates n =>
      conj (periodLiftCharacter (gridPoint (2*Real.pi/L) k) z.2) * F z) :=
    (Complex.continuous_conj.measurable.comp (hC.measurable.comp measurable_snd)).mul hF
  exact (h'.stronglyMeasurable.integral_prod_right' (ν := periodLiftCellMeasure L)).measurable.const_mul _

private theorem periodLiftCellFourierCoeff_bound {F : ℝ × Coordinates n → ℂ}
    {M : ℝ → ℝ} (hM : ∀ t x, ‖F (t,x)‖ ≤ M t) (k : Grid n) (t : ℝ) :
    ‖periodLiftCellFourierCoeff L F k t‖ ≤ Real.sqrt (L⁻¹ ^ n) * L^n * M t := by
  rw [periodLiftCellFourierCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  haveI : IsFiniteMeasure (periodLiftCellMeasure (n := n) L) :=
    ⟨by rw [Measure.restrict_apply_univ, periodCell_volume (Fact.out : 0 < L)]
        exact ENNReal.ofReal_lt_top⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : Coordinates n in periodCell L, M t := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
      refine .of_forall fun x => ?_
      simp only [periodLiftCharacter, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM t x
    _ = _ := by
      rw [setIntegral_const]
      change (volume (periodCell (n := n) L)).toReal • M t = _
      rw [periodCell_volume (Fact.out : 0 < L),
        ENNReal.toReal_ofReal (pow_nonneg (Fact.out : 0 < L).le _), smul_eq_mul]

private theorem periodLiftSpatialFourier_summable {n : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (η : 𝓢(Coordinates n, ℂ)) (u : Coordinates n) :
    Summable (fun k : Grid n => ‖periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k-u)‖) := by
  let d := n+1
  have hd : (n : ℝ) < 2*d := by
    simp only [d, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨A,hA,hG⟩ := periodLiftSpatialFourier_schwartz_decay (d := d) (by dsimp [d]; omega) η
  obtain ⟨B,hB,hGrid⟩ := normalized_period_inverseBracketPow hd
  let D (k : Grid n) := periodLiftDecay d (gridPoint (2*Real.pi/L) k-u)
  have hD (k : Grid n) : 0 ≤ D k := periodLiftDecay_nonneg _
  have hRow : ENNReal.ofReal (L⁻¹ ^ n) * ∑' k, ENNReal.ofReal (D k) ≤ B := hGrid L hL u
  have hS : Summable D := by
    have hfin := ENNReal.lt_top_of_mul_ne_top_right (hRow.trans_lt hB).ne
      (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr (by linarith : 0 < L)) n)).ne'
    simpa only [ENNReal.toReal_ofReal (hD _)] using ENNReal.summable_toReal hfin.ne
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hG _) (hS.mul_left A)

def periodLiftCellH7Coeff (L : ℝ) (F : ℝ × Coordinates n → ℂ) (σ : ℝ) (k : Grid n) : ℂ :=
  periodLiftH7Damp σ (gridPoint (2*Real.pi/L) k) * angularFourier (periodLiftCellFourierCoeff L F k) σ

/-- For a jointly measurable periodic kernel with a time-integrable
uniform bound, literal Schwartz multiplication in Euclidean space has
the exact countable mixed Fourier representation. -/
theorem periodLiftAngularSpaceTimeFourier_periodic (hL : 1 ≤ L)
    {F : ℝ × Coordinates n → ℂ} (hF : Measurable F)
    (hp : ∀ t x (k : Grid n), F (t,x+gridPoint L k) = F (t,x))
    {M : ℝ → ℝ} (hM : ∀ t x, ‖F (t,x)‖ ≤ M t) (hMI : Integrable M)
    (η : 𝓢(Coordinates n, ℂ)) (σ : ℝ) (u : Coordinates n) :
    periodLiftH7Damp σ u *
        periodLiftAngularSpaceTimeFourier (fun z => η z.2 * F z) σ u =
      periodLiftH7Fourier L (periodLiftSpatialFourier η) (periodLiftCellH7Coeff L F) (σ,u) := by
  let S : ℂ := Real.sqrt (L⁻¹ ^ n)
  let p (k : Grid n) := gridPoint (2*Real.pi/L) k
  let w (k : Grid n) := periodLiftSpatialFourier η (p k - u)
  let c (k : Grid n) := periodLiftCellFourierCoeff L F k
  let E (t : ℝ) := Complex.exp (↑(-(σ*t)) * Complex.I)
  let D := Real.sqrt (L⁻¹ ^ n) * L^n
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Fact.out : 0 < L).le _)
  have hE : Continuous E := by unfold E; fun_prop
  have hE₁ (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hcM (k : Grid n) (t : ℝ) : ‖c k t‖ ≤ D * M t :=
    periodLiftCellFourierCoeff_bound hM k t
  have hc (k : Grid n) : Measurable (c k) := periodLiftCellFourierCoeff_measurable hF k
  have hw : Summable (fun k => ‖w k‖) := periodLiftSpatialFourier_summable hL η u
  let V (k : Grid n) (t : ℝ) := E t * (S * w k * c k t)
  have hV (k : Grid n) : Measurable (V k) :=
    hE.measurable.mul (measurable_const.mul (hc k))
  have hVD (k : Grid n) (t : ℝ) : ‖V k t‖ ≤ ‖S‖ * ‖w k‖ * D * M t := by
    simp only [V, norm_mul, hE₁, one_mul, mul_assoc (‖S‖ * ‖w k‖)]
    exact mul_le_mul_of_nonneg_left (hcM k t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hVS : (∑' k, ∫⁻ t, ‖V k t‖ₑ) ≠ ∞ := by
    have hMInf : (∫⁻ t, ENNReal.ofReal (M t)) < ∞ :=
      (lintegral_mono fun t => Real.ofReal_le_enorm _).trans_lt
        (hasFiniteIntegral_iff_enorm.mp hMI.hasFiniteIntegral)
    have hle (k : Grid n) : (∫⁻ t, ‖V k t‖ₑ) ≤
        ENNReal.ofReal (‖S‖ * ‖w k‖ * D) * ∫⁻ t, ENNReal.ofReal (M t) := by
      have hB : 0 ≤ ‖S‖ * ‖w k‖ * D := by positivity
      refine (lintegral_mono (fun t => ?_)).trans_eq (lintegral_const_mul'
        (ENNReal.ofReal (‖S‖ * ‖w k‖ * D)) _ ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_mul hB]
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hVD k t)
    have hsum : Summable (fun k => ‖S‖ * ‖w k‖ * D) := (hw.mul_left _).mul_right _
    refine ((ENNReal.tsum_le_tsum hle).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMInf
  have hChi : Continuous (periodLiftCharacter (-u)) := by unfold periodLiftCharacter; fun_prop
  have hI : Integrable (fun z : ℝ × Coordinates n => E z.1 *
      (periodLiftCharacter (-u) z.2 * (η z.2 * F z))) ((volume : Measure ℝ).prod volume) := by
    have hm : Measurable (fun z : ℝ × Coordinates n => E z.1 *
        (periodLiftCharacter (-u) z.2 * (η z.2 * F z))) :=
      (hE.measurable.comp measurable_fst).mul ((hChi.measurable.comp measurable_snd).mul
        ((η.continuous.measurable.comp measurable_snd).mul hF))
    refine (hMI.mul_prod η.integrable.norm).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    simp only [norm_mul, hE₁, periodLiftCharacter, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [mul_comm (M z.1)]
    exact mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _)
  have hEq (t : ℝ) : (∫ x, E t * (periodLiftCharacter (-u) x * (η x * F (t,x)))) =
      ∑' k, V k t := by
    obtain ⟨hF₂,hS⟩ := periodLift_pairing_tsum (F := fun x => F (t,x))
      hL (hF.comp (measurable_const.prodMk measurable_id))
      (hp t) (hM t) η u
    have hCRepr (k : Grid n) : (periodLiftCellFourierBasis n L).repr (hF₂.toLp (fun x => F (t,x))) k =
        c k t := (periodLiftCellFourierCoeff_eq_repr F t k hF₂).symm
    simp_rw [hCRepr] at hS
    rw [integral_const_mul]
    have he (x : Coordinates n) : periodLiftCharacter (-u) x * (η x * F (t,x)) =
        periodLiftCharacter (-u) x * η x * F (t,x) := (mul_assoc _ _ _).symm
    simp_rw [he]
    rw [← hS.tsum_eq, ← tsum_mul_left]
  have hVK (k : Grid n) : (∫ t, V k t) = S * w k * angularFourier (c k) σ := by
    rw [angularFourier_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    change E t * (S * w k * c k t) = (S * w k) * (E t * c k t)
    ring
  unfold periodLiftAngularSpaceTimeFourier periodLiftH7Fourier periodLiftCellH7Coeff
  change periodLiftH7Damp σ u *
      (∫ z : ℝ × Coordinates n, E z.1 * (periodLiftCharacter (-u) z.2 * (η z.2 * F z))
        ∂((volume : Measure ℝ).prod volume)) =
    S * ∑' k, periodLiftH7Kernel (periodLiftSpatialFourier η) σ u (p k) *
      (periodLiftH7Damp σ (p k) * angularFourier (c k) σ)
  rw [integral_prod _ hI]
  simp_rw [hEq]
  rw [integral_tsum (fun k => (hV k).aestronglyMeasurable) hVS]
  simp_rw [hVK, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← mul_assoc (periodLiftH7Kernel _ _ _ _), periodLiftH7Kernel_mul_damp]
  ring

end PAM4D
