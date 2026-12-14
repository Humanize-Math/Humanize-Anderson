import FixedMass.PhysicalRoughWindowPoly
import FixedMass.PhysicalRoughWindowGeometry
import FixedMass.PhysicalRoughPolyGeometry

/-! The actual finite-window rough-square bound with all reading radii and
colours chosen from the relative scale. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalScreeningRoughWindow_logarithmic
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B D a : ℝ, 0 < B ∧ 0 ≤ D ∧ 0 < a ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L z₀ M : ℝ} (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ → 0 ≤ M →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (z : UnitTorus) (H : ℝ), 0 ≤ H →
      let J := physicalRoughWindowCells N z r ρ M
      let u := physicalRoughPolyLog (ρ/r) M
      μ.real {p | 3*(B*u^4*H+16*z₀^2*(J.card : ℝ)+D) <
        ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ U (unitCoarseGridCentre N i) p)^2} ≤
      B*u^4*(1+2*Real.exp 1)^J.card*Real.exp (-(a*L*H)) := by
  obtain ⟨B₀,γ,a,hB₀,hγ,ha,hSquare⟩ := exists_measure_physicalScreeningRoughWindow_square_gt_le hm hδ hα hc hA hz₁
  let k := 64*Real.pi+4/γ
  have hk : 0 < k := by
    have := Real.pi_pos
    dsimp only [k]
    positivity
  let B := (8*(k+T)+3)^4
  let D := (4:ℝ)^4*B₀^2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B,D,a,hB,hD,ha,?_⟩
  intro Ω _ P _ N n hN φ W Binit ε r ρ L z₀ M hBinit hε hr hρ hL hz₀ hzUpper hρr h₁ hπ hTime
    hNlo hNhi hM strength C₀ q hReach μ U hGap ht K V hTail z H hH J u
  let R := k*u*ρ
  let Rread := R+screeningScheduleInputReach q
  let E := Rread+ε*φ.radius
  let b := ⌈2*(N:ℝ)*E⌉₊
  let e := B₀*Real.exp (-(γ*(R/ρ)))
  have hu : 1 ≤ u := one_le_physicalRoughPolyLog _ hM
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRadius : ρ ≤ R/(64*Real.pi) := by
    have hπ₀ : 0 < 64*Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hK : 64*Real.pi ≤ k := le_add_of_nonneg_right (by positivity)
    have hKu : k ≤ k*u := by
      exact (mul_le_mul_of_nonneg_left hu hk.le).trans' (mul_one k).ge
    apply (le_div_iff₀ hπ₀).2
    simpa only [R,mul_comm ρ] using mul_le_mul_of_nonneg_right (hK.trans hKu) hρ.le
  have hReach₀ : 0 ≤ screeningScheduleInputReach q := by
    unfold screeningScheduleInputReach
    exact Finset.sum_nonneg fun i _ => (q i).inputReach_nonneg
  have hRread : 0 ≤ Rread := add_nonneg hR.le hReach₀
  have hE : 0 ≤ E := add_nonneg hRread (mul_nonneg hε.le φ.radius_nonneg)
  have hE' : E ≤ (k*u+T)*ρ := by
    dsimp only [E,Rread,R]
    linarith only [hReach,add_mul (k*u) T ρ]
  obtain ⟨hColour,hPal⟩ := nonlinear_logPalette_ceil_bounds hN hρ hE hk.le hT hu hNlo hE'
  have hSquare' := hSquare hN φ W hBinit hε hρ hL hz₀ hzUpper h₁ hπ hTime hRadius hRread
    hColour strength C₀ q (le_refl Rread) hGap hTail J H
  have hγk : 4 ≤ γ*k := by
    dsimp only [k]
    have h0 := mul_nonneg hγ.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) Real.pi_pos.le)
    rw [mul_add,mul_div_cancel₀ _ (ne_of_gt hγ)]
    linarith only [h0]
  have hq : 0 < ρ/r := div_pos hρ hr
  have hq₁ : ρ/r ≤ 1 := (div_le_one hr).2 hρr
  have hErr : e^2*(J.card : ℝ) ≤ D := by
    have h := physicalRoughPoly_exp_sq_card_le hq hq₁ hM hγk hB₀ (Nat.cast_nonneg J.card)
      (physicalRoughWindowCells_card_le hN z hr hρ hρr hM hNlo hNhi)
    have hRρ : R/ρ = k*u := by dsimp only [R]; exact mul_div_cancel_right₀ _ hρ.ne'
    simpa only [e,hRρ,u,D] using h
  have hTreshold : 3*((((2*b+1)^4:ℕ):ℝ)*H+(16*z₀^2+e^2)*(J.card : ℝ)) ≤
      3*(B*u^4*H+16*z₀^2*(J.card : ℝ)+D) := by
    have hP := mul_le_mul_of_nonneg_right hPal hH
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [add_mul]
    dsimp only [B] 
    linarith only [hP,hErr]
  have hIncl : {p | 3*(B*u^4*H+16*z₀^2*(J.card : ℝ)+D) <
        ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ U (unitCoarseGridCentre N i) p)^2} ⊆
      {p | 3*((((2*b+1)^4:ℕ):ℝ)*H+(16*z₀^2+e^2)*(J.card : ℝ)) <
        ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ U (unitCoarseGridCentre N i) p)^2} := by
    intro p hp
    exact mem_setOf.2 (lt_of_le_of_lt hTreshold (mem_setOf.1 hp))
  exact (measureReal_mono (μ := μ) hIncl).trans (hSquare'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPal (by positivity)) (Real.exp_nonneg _)))

end FixedMass
