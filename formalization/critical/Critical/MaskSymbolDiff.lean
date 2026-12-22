import Critical.MaskSymbolSlice

/-!
# Lattice bounds for the anisotropic screening kernel

The zero-order estimate holds for every radius up to one. Higher
differences use the translated Gaussian strip at subunit step size.
-/
noncomputable section
namespace Critical.Shield.Symbol
open PAM4D FixedMass Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem gaussian (n : ℕ) (hn : n ≤ 16) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 < K ∧
      ∀ {G : KineticMatrix}, matrixCube G (1/8) →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → (n = 0 ∨ 4*Real.pi*r ≤ 1) →
      ∀ i : Fin 4, ∀ k : Grid 4, ‖correctionGridDifference i (coeff G r) n k‖ ≤
        B * r ^ n / r ^ 2 * Real.exp (-K * (r ^ 2 * squareSum (periodicFrequency 1 k))) := by
  obtain ⟨D,hD,hStrip⟩ := decay
  obtain ⟨A,K,hA,hK,hDiff⟩ := exists_norm_complexForwardDifference_le_gaussian n
  let C := min K (1 / 2)
  have hC : 0 < C := lt_min hK (by norm_num)
  refine ⟨D * A * (4 * Real.pi) ^ n, C/2, by positivity, by positivity,?_⟩
  intro G hG r hr hr₁ hStep i k
  let p := r • periodicFrequency 1 k
  obtain ⟨a,b,c,hb,hc,hc',h⟩ := along hG p i
  have hq := (hG.elliptic p).1
  have h0 := h 0
  simp only [Pi.single_zero, add_zero, mul_zero] at h0
  rw [h0, show squareSum p = r^2 * squareSum (periodicFrequency 1 k) from
    squareSum_smul _ _] at hq
  let d := min (c*(2*Real.pi*r)) 1
  have hd : 0 ≤ d := by unfold d; positivity
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hd₂ : c*(2*Real.pi*r) ≤ 4*Real.pi*r := by
    linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2*Real.pi*r)]
  have he : complexForwardDifference (c*(2*Real.pi*r)) (arc r b) n (a:ℂ) =
      complexForwardDifference d (arc r b) n (a:ℂ) := by
    rcases hStep with hStep|hStep
    · rw [hStep]; rfl
    · rw [show d = _ from min_eq_left (hd₂.trans hStep)]
  have hStrip' (z : ℂ) (hz : |z.im| ≤ (0:ℝ) + (n:ℝ)/64) : |z.im| ≤ 1/4 := by
    have hn' : (n:ℝ) ≤ 16 := by exact_mod_cast hn
    linarith only [hz,hn']
  have hFD := hDiff (f := arc r b) (r := 0) (A := D * Real.exp (-b/2)) (h := d)
    (by positivity) hd hd₁ (fun z hz => analytic r hb z (hStrip' z hz))
    (fun z hz => hStrip hr hr₁ hb z (hStrip' z hz)) (a:ℂ) (by simp)
  rw [Complex.ofReal_re] at hFD
  have hx : Real.exp (-b/2) * Real.exp (-K*a^2) ≤
      Real.exp (-(C/2) * (r^2 * squareSum (periodicFrequency 1 k))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₁ : C*b ≤ 1/2*b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb
    have h₂ : C*a^2 ≤ K*a^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg a)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hq hC.le]
  rw [diff_eq hr hb i n k a h, he, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  refine (mul_le_mul_of_nonneg_left hFD (inv_nonneg.mpr (sq_nonneg r))).trans ?_
  calc
    _ = D*A*d^n/r^2 * (Real.exp (-b/2) * Real.exp (-K*a^2)) := by ring
    _ ≤ D*A*(4*Real.pi*r)^n/r^2 *
        Real.exp (-(C/2) * (r^2 * squareSum (periodicFrequency 1 k))) := by
      have hd' : d ≤ 4*Real.pi*r := (min_le_left _ _).trans hd₂
      exact mul_le_mul (by gcongr) hx (by positivity) (by positivity)
    _ = _ := by rw [mul_pow (4*Real.pi)]; ring

theorem diff_sum (n : ℕ) (hn : n ≤ 16) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → (n = 0 ∨ 4*Real.pi*r ≤ 1) → ∀ i : Fin 4,
      Summable (fun k => ‖correctionGridDifference i (coeff G r) n k‖) ∧
        (∑' k, ‖correctionGridDifference i (coeff G r) n k‖) ≤ B*r^n/r^6 := by
  obtain ⟨A,K,hA,hK,hD⟩ := gaussian n hn
  obtain ⟨C,hC,hGauss⟩ := exists_gaussian_frequency_tsum_bound hK
  refine ⟨A * C,by positivity,?_⟩
  intro G hG r hr hr₁ hStep i
  let f (k : Grid 4) := ‖correctionGridDifference i (coeff G r) n k‖
  let g (k : Grid 4) := Real.exp (-K * (r^2 * squareSum (periodicFrequency 1 k)))
  let D := A * r^n / r^2
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have ⟨hs,hb⟩ := hGauss hr hr₁
  have hFG (k : Grid 4) : f k ≤ D * g k := hD hG hr hr₁ hStep i k
  have hF : Summable f := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFG (hs.mul_left D)
  refine ⟨hF,?_⟩
  change ∑' k, f k ≤ A * C * r^n / r^6
  calc
    _ ≤ ∑' k, D * g k := hF.tsum_le_tsum hFG (hs.mul_left D)
    _ ≤ D * (C / r^4) := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb hD₀
    _ = _ := by dsimp only [D]; field_simp [hr.ne']; ring

theorem coeff_sum :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix}, matrixCube G (1/8) →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Summable (fun k => ‖coeff G r k‖) ∧
      (∑' k, ‖coeff G r k‖) ≤ B/r^6 := by
  obtain ⟨B,hB,h⟩ := diff_sum 0 (by decide)
  refine ⟨B,hB,?_⟩
  intro G hG r hr hr₁
  simpa only [correctionGridDifference,pow_zero,mul_one] using h hG hr hr₁ (.inl rfl) 0

end Critical.Shield.Symbol
