import FixedMass.PhysicalInitialQuadraticTail
import FixedMass.PhysicalKernelSourceCellMoments
import FixedMass.RoughIntegralMoments

/-! Exact microscopic source-cell moments for the initial quadratic correction
to the screened effective potential. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalQuadraticCorrectionKernel {Ω : Type*} [MeasurableSpace Ω] {m ρ t : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U : ScreeningPotentialSection Ω)
    (p : (UnitTorus × UnitTorus) × Ω) : ℝ :=
  (physicalHeatSmoothedKernel ht
      (effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator p.2)) p.1 -
    physicalHeatSmoothedKernel ht (U.operator p.2) p.1).re

set_option maxHeartbeats 850000 in
theorem measurable_physicalQuadraticCorrectionKernel {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U : ScreeningPotentialSection Ω) :
    Measurable (physicalQuadraticCorrectionKernel hm hρ ht U) :=
  Complex.continuous_re.measurable.comp ((measurable_physicalHeatKernelField ht _
    (fun f ↦ (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst)).sub
    (measurable_physicalHeatKernelField ht _ U.operator_measurable))

set_option maxHeartbeats 1300000 in
theorem integral_abs_physicalKernelScaleEnvelope_pow_le_of_complex_eLpNorm
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ρ D γ : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (hγ : 0 < γ) {n : ℕ} (hn : 0 < n)
    (Q : (UnitTorus × UnitTorus) × Ω → ℂ) (hQ : Measurable Q)
    (x y : UnitTorus)
    (hBound : eLpNorm (fun ω ↦ Q ((x,y),ω)) n P ≤
      ENNReal.ofReal (D*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ))))) :
    let F (ω : Ω) := physicalKernelScaleEnvelope ρ (fun p ↦ (Q p).re) ((x,y),ω)
    let B := (1+(16+1)/γ)^16*D
    Integrable (fun ω ↦ |F ω|^n) P ∧ (∫ ω, |F ω|^n ∂P) ≤ B^n := by
  intro F B
  let a := ρ^6*(1+dist x y/ρ)^16
  let X (ω : Ω) := Q ((x,y),ω)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hX : Measurable X := hQ.comp (measurable_const.prodMk measurable_id)
  have hRX : Measurable (fun ω ↦ (X ω).re) := Complex.continuous_re.measurable.comp hX
  have hF : Measurable F := hRX.const_mul a
  have hNorm : eLpNorm F n P ≤ ENNReal.ofReal B := by
    change eLpNorm (a • (fun ω ↦ (X ω).re)) n P ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg ha]
    have hMon : eLpNorm (fun ω ↦ (X ω).re) n P ≤ eLpNorm X n P :=
      eLpNorm_mono_nnnorm (fun ω ↦ by
        exact_mod_cast (show ‖(X ω).re‖ ≤ ‖X ω‖ by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (X ω)))
    refine (mul_le_mul_left' (hMon.trans hBound) _).trans ?_
    rw [← ENNReal.ofReal_mul ha]
    apply ENNReal.ofReal_le_ofReal
    have hE := one_add_pow_le_scaled_exp hγ (div_nonneg (dist_nonneg : 0 ≤ dist x y) hρ.le) 16
    let d := dist x y/ρ
    have h₀ : a*(D*ρ⁻¹^6*Real.exp (-(γ*d))) = (1+d)^16*D*Real.exp (-(γ*d)) := by
      dsimp only [a,d]
      rw [inv_pow]
      field_simp [hρ.ne'] <;> ring
    rw [h₀]
    change (1+d)^16*D*Real.exp (-(γ*d)) ≤ B
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hD) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [B,d]
    simp only [Nat.cast_ofNat]
    rw [show (1+(16+1)/γ)^16*Real.exp (γ*(dist x y/ρ))*D*Real.exp (-(γ*(dist x y/ρ))) =
      ((1+(16+1)/γ)^16*D)*(Real.exp (γ*(dist x y/ρ))*Real.exp (-(γ*(dist x y/ρ)))) by ring,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hMem : MemLp F n P := ⟨hF.aestronglyMeasurable,hNorm.trans_lt ENNReal.ofReal_lt_top⟩
  have hI : Integrable (fun ω ↦ |F ω|^n) P := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast,Real.norm_eq_abs] using
      hMem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _)
  have hNorm' : eLpNorm (fun ω ↦ |F ω|) n P ≤ ENNReal.ofReal B := by
    simpa only [← Real.norm_eq_abs,eLpNorm_norm] using hNorm
  exact ⟨hI,(eLpNorm_nonneg_nat_le_iff P (fun ω ↦ abs_nonneg (F ω)) hB hn hI).1 hNorm'⟩

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_integral_initialQuadraticSourceCell_pow_le
    (φ : UnitTorusMollifier) {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm r : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 → c*ε ≤ 1 →
      2*Real.pi*(c*ε) ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 → (hr : 0 < r) →
      [Fact (0 < (1 : ℝ)/(c*ε))] →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ (c*ε)^4 →
      ∀ {b w : ℝ}, 0 ≤ b → 0 < w → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^2)*w) →
      ∀ n : ℕ,
      let ρ := c*ε
      let hρ := mul_pos hc hε
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Z (ω : Ω) := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U) ψ S ω /
        ((ρ/r)^2*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧
        (∫ ω, |Z ω|^n ∂P) ≤ (B₀*b*(coupling strength ε+ρ^2 * |counterterm|)^2*n)^n := by
  obtain ⟨C,γ,hC,hγ,hQ⟩ := φ.exists_initialEffectiveQuadraticKernel_eLpNorm hm hδ hδsmall hα hc
  obtain ⟨A,hA,hCell⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  let a := (1+(16+1)/γ)^16
  refine ⟨A*a*C,by dsimp only [a]; positivity,?_⟩
  intro Ω _ P _ W B ε strength counterterm r hB hε hs hε₁ hClear hSize hTerm h₁ hπ hTime hr _
    ψ S hS hSVolume b w hb hw hψ n ρ hρ ht U Z
  by_cases hn : n = 0
  · simp [hn]
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let Q (p : (UnitTorus × UnitTorus) × Ω) : ℂ :=
    physicalHeatSmoothedKernel ht (effectivePotential K (U.operator p.2)) p.1 -
      physicalHeatSmoothedKernel ht (U.operator p.2) p.1
  let D := C*(coupling strength ε+ρ^2 * |counterterm|)^2*(n:ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hMq : Measurable Q := (measurable_physicalHeatKernelField ht _
    (fun f ↦ (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst)).sub
    (measurable_physicalHeatKernelField ht _ U.operator_measurable)
  have hP (x y : UnitTorus) := integral_abs_physicalKernelScaleEnvelope_pow_le_of_complex_eLpNorm P
    hρ hD hγ (Nat.pos_of_ne_zero hn) Q hMq x y (by
      have h := hQ W hB hε hs hε₁ hClear hSize hTerm h₁ hπ hTime x y n (Nat.pos_of_ne_zero hn)
      refine h.trans_eq ?_
      congr 1
      dsimp only [D,ρ]
      ring)
  obtain ⟨hI,hLe⟩ := hCell P hρ hr hb hw _ (measurable_physicalQuadraticCorrectionKernel hm hρ ht U)
    ψ S hS hSVolume hψ (show 0 ≤ a*D by dsimp only [a]; positivity) (Nat.pos_of_ne_zero hn) hP
  exact ⟨hI,hLe.trans_eq (by dsimp only [a,D]; ring)⟩

end FixedMass
