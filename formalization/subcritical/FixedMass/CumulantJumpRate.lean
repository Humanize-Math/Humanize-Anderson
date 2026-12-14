import FixedMass.PhysicalCumulantWeightedJump

/-! The inverse-power consequence of the actual weighted jump estimate
in v9, §4.1. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem eventually_const_mul_natPow_exp_neg_le {a C b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : ℕ) : ∀ᶠ L : ℝ in atTop, C * (L^p * Real.exp (-(a*L))) ≤ b := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) a ha).const_mul C
  have h' : Tendsto (fun L : ℝ ↦ C * (L ^ (p : ℝ) * Real.exp (-(a*L)))) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_mul] using h
  simpa only [Real.rpow_natCast] using h'.eventually_le_const hb

theorem eventually_physicalJumpExceptionBound_le_exp {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      physicalJumpExceptionBound B L L (Real.exp (-(c*L))) ≤ Real.exp (-(c/2*L)) := by
  let a := (B/8)^4
  let M := (2*(1+2*B))^4
  let K := (22 : ℝ)^4 * (M+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h₀ := eventually_const_mul_natPow_exp_neg_le (a := c/2) (C := K) (half_pos hc) zero_lt_one 6
  filter_upwards [h₀,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (c/a)] with L hSmall hL hQuad
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hVoid : Real.exp (-(a*L^2)) ≤ Real.exp (-(c*L)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hQuad) hL₀
    nlinarith only [h]
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  calc
    _ ≤ (22*L)^4 * (M*L^2*Real.exp (-(c*L)) + Real.exp (-(c*L))) := by
      apply mul_le_mul_of_nonneg_left (add_le_add_left hVoid _) (pow_nonneg (by positivity) 4)
    _ = (22*L)^4 * ((M*L^2+1)*Real.exp (-(c*L))) := by ring
    _ ≤ (22*L)^4 * (((M+1)*L^2)*Real.exp (-(c*L))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) (pow_nonneg (by positivity) 4)
      rw [add_mul,one_mul]
      exact add_le_add_left hL₂ _
    _ = K * (L^6 * Real.exp (-(c*L))) := by dsimp only [K]; ring
    _ = (K * (L^6 * Real.exp (-(c/2*L)))) * Real.exp (-(c/2*L)) := by
      calc
        _ = (K * L^6) * (Real.exp (-(c/2*L)) * Real.exp (-(c/2*L))) := by
          rw [← Real.exp_add,show -(c/2*L) + -(c/2*L) = -(c*L) by ring]
          ring
        _ = _ := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_nonneg _) hSmall

private theorem eventually_const_mul_pow_exp_le_inv_pow {a C : ℝ} (ha : 0 < a) (p N : ℕ) :
    ∀ᶠ L : ℝ in atTop, C * (L^p * Real.exp (-(a*L))) ≤ (1/3) * L⁻¹^N := by
  filter_upwards [eventually_const_mul_natPow_exp_neg_le (C := C) ha (show 0 < (1/3 : ℝ) by norm_num) (p+N),
    eventually_ge_atTop (1 : ℝ)] with L h hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  apply le_of_mul_le_mul_right _ (pow_pos hL₀ N)
  calc
    _ = C * (L^(p+N) * Real.exp (-(a*L))) := by rw [pow_add]; ring
    _ ≤ 1/3 := h
    _ = (1/3) * L⁻¹^N * L^N := by rw [mul_assoc,← mul_pow,inv_mul_cancel₀ hL₀.ne',one_pow,mul_one]

theorem eventually_weightedJump_bound_le_inverse_pow {B c C D γ β : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D) (hγ : 0 < γ) (hβ : 0 < β)
    (ell k N : ℕ) (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop,
      (16 : ℝ)^ell * L^(4*ell) * (1+2*L)^8 *
        (C * (Real.exp (-γ*L) + (physicalJumpExceptionBound B L L (Real.exp (-(c*L)))) ^ (1 / (k : ℝ)))) +
        D * Real.exp (-(β*L/4)) ≤ L⁻¹ ^ N := by
  let K := (16 : ℝ)^ell * 3^8 * C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hRate : 0 < c/2/k := div_pos (half_pos hc) hk₀
  filter_upwards [eventually_const_mul_pow_exp_le_inv_pow (C := K) hγ (4*ell+8) N,
    eventually_const_mul_pow_exp_le_inv_pow (C := K) hRate (4*ell+8) N,
    eventually_const_mul_pow_exp_le_inv_pow (C := D) (show 0 < β/4 by positivity) 0 N,
    eventually_physicalJumpExceptionBound_le_exp hB hc,eventually_ge_atTop (1 : ℝ)] with L h₁ h₂ h₃ hRare hL
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hGeom : (16 : ℝ)^ell * L^(4*ell) * (1+2*L)^8 * C ≤ K * L^(4*ell+8) := by
    calc
      _ ≤ (16 : ℝ)^ell * L^(4*ell) * (3*L)^8 * C := by gcongr; linarith only [hL]
      _ = _ := by dsimp only [K]; rw [mul_pow,pow_add]; ring
  have hRare' : (physicalJumpExceptionBound B L L (Real.exp (-(c*L)))) ^ (1 / (k : ℝ)) ≤
      Real.exp (-(c/2/k*L)) := by
    refine (Real.rpow_le_rpow (physicalJumpExceptionBound_nonneg (Real.exp_nonneg _)) hRare (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have hPos : 0 ≤ (16 : ℝ)^ell * L^(4*ell) * (1+2*L)^8 * C := by positivity
  have hSum : 0 ≤ Real.exp (-γ*L) + (physicalJumpExceptionBound B L L (Real.exp (-(c*L)))) ^ (1 / (k : ℝ)) :=
    add_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (physicalJumpExceptionBound_nonneg (Real.exp_nonneg _)) _)
  have hFar : D * Real.exp (-(β*L/4)) ≤ (1/3) * L⁻¹^N := by
    simpa only [pow_zero,one_mul,div_mul_eq_mul_div] using h₃
  calc
    _ ≤ K * L^(4*ell+8) * (Real.exp (-γ*L) + Real.exp (-(c/2/k*L))) + D * Real.exp (-(β*L/4)) := by
      rw [← mul_assoc ((16 : ℝ)^ell * L^(4*ell) * (1+2*L)^8) C]
      exact add_le_add_right (mul_le_mul hGeom (add_le_add_left hRare' _) hSum
        (mul_nonneg hK (pow_nonneg hL₀ _))) _
    _ = K * (L^(4*ell+8) * Real.exp (-(γ*L))) + K * (L^(4*ell+8) * Real.exp (-(c/2/k*L))) +
        D * Real.exp (-(β*L/4)) := by ring
    _ ≤ _ := (add_le_add (add_le_add h₁ h₂) hFar).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem exists_physicalScreenedCumulant_weighted_lastJump_inverse_pow
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A B c : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hB : 16 ≤ B) (hc : 0 < c) (hCard : 0 < Fintype.card I) (e : I × Bool ≃ Fin (ell+1)) (N : ℕ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let μ₀ := physicalScreeningProductLaw P L q₀
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5 * Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator p)) →
      ∀ (marked : I → Bool),
      let F₀ := physicalRelativeCumulant μ₀ ht (physicalScreenedCumulantOperatorSlots hm hr marked U₀) e
      let F₁ := physicalRelativeCumulant μ ht (physicalScreenedCumulantOperatorSlots hm hr marked U₁) e
      scaledCumulantNorm (cumulantScalePower ell marked) r (fun x ↦ F₁ x - F₀ x) ≤ L⁻¹ ^ N := by
  obtain ⟨C,D,γ,β,hC,hD,hγ,hβ,hJump⟩ :=
    exists_physicalScreenedCumulant_weighted_lastJump (P := P) hm hδ hα hA hCard e
  obtain ⟨L₀,hRate⟩ := eventually_atTop.1 (eventually_weightedJump_bound_le_inverse_pow
    ((show 0 < (16 : ℝ) by norm_num).trans_le hB) hc hC hD hγ hβ ell (Fintype.card I) N hCard)
  refine ⟨max (max 1 (32*Real.pi)) L₀,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro n φ W Bclamp ε L hBclamp hε hL strength counterterm q Q r hr ht q₀ U μ μ₀ U₀ U₁
    hr₁ hπr hTime hWidth hSmall hDelta hPad hRare hGap₀ hGap₁ marked F₀ F₁
  have hH : max 1 (32*Real.pi) ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 0 ≤ L := (zero_le_one.trans (le_max_left _ _)).trans hH
  have h := hJump φ W (H := L) (T := L) hBclamp hB hε hH hL₁ (Real.exp_nonneg _) strength counterterm L q
    hr₁ hπr hTime hWidth hSmall hDelta hPad hRare hGap₀ hGap₁ marked
  exact h.trans (hRate L ((le_max_right _ _).trans hL))

end FixedMass
