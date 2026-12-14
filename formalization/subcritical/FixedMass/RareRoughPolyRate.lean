import FixedMass.PhysicalRoughPolyGeometry

/-! At fixed relative limiting radius and fixed window the square-sum
bound gives an exponentially rare exceptional event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

theorem eventually_rareRoughPoly_exclusion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {L q z₀ : ℕ → ℝ} {a B D η M P : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hη : 0 < η) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hL : Tendsto L atTop atTop) (hq : Tendsto q atTop (𝓝 η)) (hz₀ : Tendsto z₀ atTop (𝓝 0))
    (card : ℕ → ℕ) (S : ∀ n, Ω n → ℝ)
    (hCard : ∀ᶠ n in atTop, (card n : ℝ) ≤ (4*(M+1)/q n)^4)
    (hConc : ∀ᶠ n in atTop,
      let H := (P+2)/a
      let u := physicalRoughPolyLog (q n) M
      (μ n).real {ω | 3*(B*u^4*H+16*(z₀ n)^2*(card n:ℝ)+D) < S n ω} ≤
        B*u^4*(1+2*Real.exp 1)^(card n)*Real.exp (-((P+2)*L n))) :
    let H := (P+2)/a
    let C := 3*(16*B*H+1+D)
    ∀ᶠ n in atTop, μ n {ω | C*(physicalRoughPolyLog η M)^4 < S n ω} ≤
      ENNReal.ofReal (Real.exp (-((P+1)*L n))) := by
  intro H C
  let v := physicalRoughPolyLog η M
  let N := (8*(M+1)/η)^4
  let F := B*(2*v)^4*(1+2*Real.exp 1)^⌈N⌉₊
  have hv : 1 ≤ v := one_le_physicalRoughPolyLog η hM
  have hv₄ : 1 ≤ v^4 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hv 4
  have hH : 0 ≤ H := div_nonneg (by linarith only [hP]) ha.le
  have hOff : ∀ᶠ n in atTop, 16*(z₀ n)^2*N < 1 := by
    have hc : Continuous (fun x : ℝ => 16*x^2*N) :=
      (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
    have h := (hc.continuousAt.tendsto.comp hz₀)
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,id_eq] at h
    exact h.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hCard,hConc,eventually_physicalRoughPoly_geometry hη hM hq,hOff,
    eventually_const_mul_exp_le hL F P] with n hnCard hnConc hnGeom hnOff hNexp
  let u := physicalRoughPolyLog (q n) M
  have hu : 0 ≤ u := zero_le_one.trans (one_le_physicalRoughPolyLog _ hM)
  have hq₀ : 0 < q n := (half_pos hη).trans_le hnGeom.1
  have hCardN : (card n : ℝ) ≤ N := by
    refine hnCard.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    calc
      _ ≤ 4*(M+1)/(η/2) := div_le_div_of_nonneg_left (by positivity) (half_pos hη) hnGeom.1
      _ = _ := by field_simp [hη.ne']; ring
  have hCardN' : card n ≤ ⌈N⌉₊ := by
    exact_mod_cast hCardN.trans (Nat.le_ceil N)
  have hOff' : 16*(z₀ n)^2*(card n : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hCardN (by positivity)).trans hnOff.le
  have hu₄ : u^4 ≤ (2*v)^4 := pow_le_pow_left₀ hu hnGeom.2 4
  have hTest : 3*(B*u^4*H +16*(z₀ n)^2*(card n:ℝ)+D) ≤ C*v^4 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu₄ hB) hH
    have h' := mul_le_mul_of_nonneg_left hv₄ (show 0 ≤ 1+D by linarith only [hD])
    dsimp only [C]
    nlinarith only [h,h',hOff']
  have hIncl : {ω | C*v^4 < S n ω} ⊆ {ω | 3*(B*u^4*H+16*(z₀ n)^2*(card n:ℝ)+D) < S n ω} := by
    intro ω hω
    exact mem_setOf.2 (lt_of_le_of_lt hTest (mem_setOf.1 hω))
  have hPrefactor : B*u^4*(1+2*Real.exp 1)^(card n) ≤ F := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hu₄ hB)
      (pow_le_pow_right₀ (by linarith only [Real.exp_pos (1:ℝ)]) hCardN') <;> positivity
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact (measureReal_mono (μ := μ n) hIncl).trans (hnConc.trans
    ((mul_le_mul_of_nonneg_right hPrefactor (Real.exp_nonneg _)).trans hNexp))

end FixedMass
