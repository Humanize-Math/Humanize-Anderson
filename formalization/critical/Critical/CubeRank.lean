import Critical.CubeSmall

/-! The two localized operators of Lemma rankapprox. Bounds on the
squared Hilbert–Schmidt norm use the requested exponential rate. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

theorem screen_rank (C K : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {R : ℝ} {T : UnitTorusOperator} {z : UnitTorus}, Restricts T z R → 0 ≤ R →
        R ≤ C*n^3*w → ∀ a : RealAxis.HeatSymbol,
          Nonempty (Approx (T * (w^2 • Screen.corr a (w^2))) (n^24) (Real.exp (-K*n))) := by
  obtain ⟨B,hB,h⟩ := spectral
  filter_upwards [eventually_ge_atTop (2:ℝ),margin_corr B K hB,
    degree_bound_eventually (2*C) (by positivity)] with n hn he hr
  intro w hl hu R T z hT hR hw' a
  have hw := (Real.exp_pos _).trans_le hl
  have hn' : 0 < n := by linarith only [hn]
  have h₁ : w^2/4 ≤ 1 := by linarith only [pow_le_pow_left₀ hw.le hu 2]
  have hg : R^2*n^2 ≤ (2*C*n^5)^2*(w^2/4) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hw' 2) (sq_nonneg _)).trans ?_
    have hb : n^8 ≤ n^10 := pow_le_pow_right₀ (by linarith only [hn]) (by decide)
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C^2*w^2)]
  obtain ⟨e⟩ := h (u := 2*C*n^5) hT (corr_decay (sq_pos_of_pos hw) a) (by norm_num) (by positivity)
    h₁ (sq_nonneg n) (by positivity) hg
  exact e.weaken hr (he w hl hu)

theorem heat_rank (C K : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
    ∀ {σ : ℝ} (hσ : 0 < σ), σ = w^2/n^2 →
      ∀ {χ : UnitTorus × UnitTorus → ℝ} (hm : Measurable χ)
        (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1),
        (∀ x y, dist x y ≤ w/20 → χ (x,y) = 1) →
        let Φ := Screen.CutHeat.operator hσ hm hc
        ∀ {R : ℝ} {T : UnitTorusOperator} {z : UnitTorus},
          Restricts T z R → 0 ≤ R → R ≤ C*n^3*w →
          Nonempty (Approx (T*Φ) (n^24) (Real.exp (-K*n))) := by
  obtain ⟨B,H,hB,hH,h⟩ := heat
  filter_upwards [eventually_ge_atTop (2:ℝ),margin_hs B H K hB hH,degree_bound_eventually C hC]
    with n hn he hr
  intro w hl hu σ hσ ht χ hm hc hi Φ R T z hT hR hw'
  have hw := (Real.exp_pos _).trans_le hl
  have hn' : 0 < n := by linarith only [hn]
  have h₁ : 2*σ ≤ 1 := by
    rw [ht,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ hw.le hu 2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 2]
  have hg : R^2*n^2 ≤ (C*n^5)^2*σ := by
    rw [ht]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hw' 2) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  obtain ⟨e⟩ := (h hw hn' hσ ht h₁ hm hc hi).2 (u := C*n^5) hT (by positivity) hg
  refine e.weaken hr ?_
  rw [ht]
  exact he w hl hu

end Critical.Cube
