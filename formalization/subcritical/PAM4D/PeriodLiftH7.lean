import PAM4D.PeriodLiftSchur
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Prod

/-! Isotropic negative Sobolev weights for spatial Fourier localization.
Time frequency is continuous on both sides and is kept fixed by the
localization. -/

open Filter Function MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def periodLiftSpaceTimeBase {n : ℕ} (σ : ℝ) (u : Coordinates n) : ℝ :=
  bracketSq u + σ ^ 2

private theorem periodLiftSpaceTimeBase_one_le {n : ℕ} (σ : ℝ) (u : Coordinates n) :
    1 ≤ periodLiftSpaceTimeBase σ u := by
  have h := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => sq_nonneg (u j))
  unfold periodLiftSpaceTimeBase bracketSq
  linarith [sq_nonneg σ]

private theorem periodLiftSpaceTimeBase_pos {n : ℕ} (σ : ℝ) (u : Coordinates n) :
    0 < periodLiftSpaceTimeBase σ u := zero_lt_one.trans_le (periodLiftSpaceTimeBase_one_le _ _)

private theorem periodLift_bracketSq_one_le {n : ℕ} (u : Coordinates n) : 1 ≤ bracketSq u := by
  simpa only [periodLiftSpaceTimeBase, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
    (periodLiftSpaceTimeBase_one_le 0 u)

private theorem periodLiftSpaceTimeBase_le {n : ℕ} (σ : ℝ) (p u : Coordinates n) :
    periodLiftSpaceTimeBase σ p ≤ 2 * periodLiftSpaceTimeBase σ u * bracketSq (p-u) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ =>
    (show (p j)^2 ≤ 2 * (u j)^2 + 2 * ((p-u) j)^2 by
      simp only [Pi.sub_apply]
      nlinarith only [sq_nonneg (p j - 2 * u j)])
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have h₁ : periodLiftSpaceTimeBase σ p ≤
      2 * (periodLiftSpaceTimeBase σ u + bracketSq (p-u) - 1) := by
    unfold periodLiftSpaceTimeBase bracketSq
    linarith [sq_nonneg σ]
  refine h₁.trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr (periodLiftSpaceTimeBase_one_le σ u))
    (sub_nonneg.mpr (periodLift_bracketSq_one_le (p-u)))]

def periodLiftH7Kernel {n : ℕ} (G : Coordinates n → ℂ) (σ : ℝ)
    (u p : Coordinates n) : ℂ :=
  (((Real.sqrt (periodLiftSpaceTimeBase σ u))⁻¹ ^ 7 *
    (Real.sqrt (periodLiftSpaceTimeBase σ p)) ^ 7 : ℝ) : ℂ) * G (p-u)

theorem periodLiftH7Kernel_bound {n : ℕ} {G : Coordinates n → ℂ} {A : ℝ}
    (hG : ∀ u, ‖G u‖ ≤ A * periodLiftDecay 9 u)
    (σ : ℝ) (u p : Coordinates n) :
    ‖periodLiftH7Kernel G σ u p‖ ≤ 128 * A * periodLiftDecay 5 (p-u) := by
  let a := Real.sqrt (periodLiftSpaceTimeBase σ u)
  let b := Real.sqrt (periodLiftSpaceTimeBase σ p)
  let c := Real.sqrt (bracketSq (p-u))
  have ha : 0 < a := Real.sqrt_pos.mpr (periodLiftSpaceTimeBase_pos _ _)
  have hb : 0 < b := Real.sqrt_pos.mpr (periodLiftSpaceTimeBase_pos _ _)
  have hD : 1 ≤ bracketSq (p-u) := periodLift_bracketSq_one_le _
  have hc : 1 ≤ c := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
  have hSa : a^2 = periodLiftSpaceTimeBase σ u := Real.sq_sqrt (periodLiftSpaceTimeBase_pos _ _).le
  have hSb : b^2 = periodLiftSpaceTimeBase σ p := Real.sq_sqrt (periodLiftSpaceTimeBase_pos _ _).le
  have hSc : c^2 = bracketSq (p-u) := Real.sq_sqrt (zero_le_one.trans hD)
  have hB : b ≤ 2*a*c := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    rw [hSb, mul_pow, mul_pow, hSa, hSc]
    refine (periodLiftSpaceTimeBase_le σ p u).trans ?_
    nlinarith only [mul_nonneg (periodLiftSpaceTimeBase_pos σ u).le (zero_le_one.trans hD)]
  have hC : c ^ 7 ≤ bracketSq (p-u) ^ 4 := by
    rw [← hSc, ← pow_mul]
    exact pow_le_pow_right₀ hc (by decide)
  have hh : a⁻¹ ^ 7 * b^7 ≤ 128 * bracketSq (p-u) ^ 4 := calc
    _ ≤ a⁻¹ ^ 7 * (2*a*c)^7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hB _) (by positivity)
    _ = 128 * c ^ 7 := by
      field_simp [ha.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by norm_num)
  unfold periodLiftH7Kernel
  change ‖((a⁻¹ ^ 7 * b^7 : ℝ) : ℂ) * G (p-u)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul hh (hG (p-u)) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold periodLiftDecay
  have hPos : 0 < bracketSq (p-u) := zero_lt_one.trans_le hD
  field_simp [hPos.ne']
  ring

def periodLiftH7Fourier {n : ℕ} (L : ℝ) (G : Coordinates n → ℂ)
    (a : ℝ → Grid n → ℂ) (z : ℝ × Coordinates n) : ℂ :=
  (Real.sqrt (L⁻¹ ^ n) : ℂ) * ∑' k, periodLiftH7Kernel G z.1 z.2
    (gridPoint (2 * Real.pi / L) k) * a z.1 k

theorem periodLiftH7Fourier_summable {L : ℝ} (hL : 1 ≤ L)
    {G : Coordinates 8 → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ u, ‖G u‖ ≤ A * periodLiftDecay 9 u)
    (σ : ℝ) (u : Coordinates 8) {a : Grid 8 → ℂ} (ha : Summable (fun k => ‖a k‖ ^ 2)) :
    Summable (fun k => ‖periodLiftH7Kernel G σ u (gridPoint (2 * Real.pi / L) k) * a k‖) := by
  obtain ⟨_,_,h⟩ := periodLiftSchur_tsum (n := 8) (d := 5) (by norm_num)
  exact (h L hL _ (128*A) (by positivity)
    (fun x k => periodLiftH7Kernel_bound hG σ x (gridPoint (2 * Real.pi / L) k)) a ha).1 u

theorem periodLiftH7Fourier_aemeasurable {L : ℝ} (hL : 1 ≤ L)
    {G : Coordinates 8 → ℂ} {A : ℝ} (hA : 0 ≤ A) (hGm : Measurable G)
    (hG : ∀ u, ‖G u‖ ≤ A * periodLiftDecay 9 u)
    {a : ℝ → Grid 8 → ℂ} (ham : ∀ k, Measurable (fun σ => a σ k))
    (ha : ∀ᵐ σ ∂(volume : Measure ℝ), Summable (fun k => ‖a σ k‖ ^ 2)) :
    AEMeasurable (periodLiftH7Fourier L G a) ((volume : Measure ℝ).prod volume) := by
  let μ : Measure (ℝ × Coordinates 8) := (volume : Measure ℝ).prod volume
  let F (k : Grid 8) (z : ℝ × Coordinates 8) :=
    periodLiftH7Kernel G z.1 z.2 (gridPoint (2 * Real.pi / L) k) * a z.1 k
  have hF (k : Grid 8) : Measurable (F k) := by
    have hW : Continuous (fun z : ℝ × Coordinates 8 =>
        ((Real.sqrt (periodLiftSpaceTimeBase z.1 z.2))⁻¹ ^ 7 *
         (Real.sqrt (periodLiftSpaceTimeBase z.1 (gridPoint (2 * Real.pi / L) k))) ^ 7 : ℝ)) := by
      unfold periodLiftSpaceTimeBase bracketSq
      have h₀ (z : ℝ × Coordinates 8) : Real.sqrt (1 + (∑ j, z.2 j ^ 2) + z.1 ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (periodLiftSpaceTimeBase_pos z.1 z.2)).ne'
      exact (((by fun_prop : Continuous (fun z : ℝ × Coordinates 8 =>
        1 + (∑ j, z.2 j ^ 2) + z.1 ^ 2)).sqrt.inv₀ h₀).pow 7).mul (by fun_prop)
    exact ((Complex.continuous_ofReal.measurable.comp hW.measurable).mul
      (hGm.comp (measurable_const.sub measurable_snd))).mul ((ham k).comp measurable_fst)
  have hae : ∀ᵐ z ∂μ, Summable (fun k => ‖a z.1 k‖ ^ 2) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ha
  have hSumAE : AEMeasurable (fun z => ∑' k, F k z) μ := by
    classical
    refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset (Grid 8)))
      (f := fun s z => ∑ k ∈ s, F k z)
      (fun s => (Finset.measurable_sum s (fun k _ => hF k)).aemeasurable) ?_
    filter_upwards [hae] with z hz
    exact (periodLiftH7Fourier_summable hL hA hG z.1 z.2 hz).of_norm.hasSum
  exact aemeasurable_const.mul hSumAE

/-- In dimension eight the mixed lift of the H⁻⁷ coordinates satisfies
a bound independent of the growing period. G is the angular Fourier
transform of a spatial localization with nine inverse bracket powers. -/
theorem periodLiftH7Fourier_energy_bound :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (G : Coordinates 8 → ℂ) (A : ℝ), 0 ≤ A → Measurable G →
      (∀ u, ‖G u‖ ≤ A * periodLiftDecay 9 u) →
      ∀ (a : ℝ → Grid 8 → ℂ), (∀ k, Measurable (fun σ => a σ k)) →
        (∀ᵐ σ ∂(volume : Measure ℝ), Summable (fun k => ‖a σ k‖ ^ 2)) →
        (∫⁻ z : ℝ × Coordinates 8, ENNReal.ofReal (‖periodLiftH7Fourier L G a z‖ ^ 2)
          ∂((volume : Measure ℝ).prod volume)) ≤
          C * ENNReal.ofReal (A^2) * ∫⁻ σ : ℝ, ∑' k, ENNReal.ofReal (‖a σ k‖ ^ 2) := by
  obtain ⟨B,hB,h⟩ := periodLiftSchur_tsum (n := 8) (d := 5) (by norm_num)
  refine ⟨B*ENNReal.ofReal (128^2 : ℝ), ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top, ?_⟩
  intro L hL G A hA hGm hG a ham ha
  have hpt : ∀ᵐ σ ∂(volume : Measure ℝ),
      (∫⁻ u : Coordinates 8, ENNReal.ofReal (‖periodLiftH7Fourier L G a (σ,u)‖ ^ 2)) ≤
      B * ENNReal.ofReal ((128*A)^2) * ∑' k, ENNReal.ofReal (‖a σ k‖ ^ 2) := by
    filter_upwards [ha] with σ hσ
    exact (h L hL _ (128*A) (by positivity)
      (fun u k => periodLiftH7Kernel_bound hG σ u (gridPoint (2 * Real.pi / L) k)) (a σ) hσ).2
  have hLm := periodLiftH7Fourier_aemeasurable hL hA hGm hG ham ha
  rw [lintegral_prod _ (hLm.norm.pow_const 2).ennreal_ofReal]
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top).ne,
    mul_pow, ENNReal.ofReal_mul (sq_nonneg (128 : ℝ)), mul_assoc, mul_assoc]
  simp only [mul_assoc]

end PAM4D
