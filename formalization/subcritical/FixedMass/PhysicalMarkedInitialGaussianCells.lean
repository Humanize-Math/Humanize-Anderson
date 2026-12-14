import FixedMass.PhysicalMarkedInitialGaussian
import FixedMass.PhysicalInitialQuadraticCells

/-! At the true microscopic start the marked source-cell moments
inherit the Gaussian scale with fourth-order spatial weights. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedInitialGaussianCellsFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalInitialMarkedCorrectionKernel {Ω : Type*} [MeasurableSpace Ω] {m ρ t : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U : ScreeningPotentialSection Ω)
    (p : (UnitTorus × UnitTorus) × Ω) : ℂ :=
  physicalHeatSmoothedKernel ht
    (effectiveMarked (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator p.2)-1) p.1

set_option maxHeartbeats 650000 in
theorem measurable_physicalInitialMarkedCorrectionKernel {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U : ScreeningPotentialSection Ω) :
    Measurable (physicalInitialMarkedCorrectionKernel hm hρ ht U) := by
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let J (ω : Ω) : UnitTorusOperator := effectiveMarked K (U.operator ω)-1
  have hJ (v : UnitTorusL2) : Measurable (fun ω => J ω v) := by
    change Measurable (fun ω => effectiveMarked K (U.operator ω) v-v)
    exact ((U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) v).snd.fst).sub_const v
  exact measurable_physicalHeatKernelField ht J hJ

set_option maxHeartbeats 800000 in
private theorem exists_integral_markedSourceCell_pow_le_of_kernel_moments {γ : ℝ} (hγ : 0 < γ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ρ r D b w : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ) (hr : 0 < r)
      (hD : 0 ≤ D) (hb : 0 ≤ b) (hw : 0 < w)
      (K : (UnitTorus × UnitTorus) × Ω → ℂ) (hK : Measurable K)
      (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^4)*w) →
      ∀ {n : ℕ}, 0 < n →
      (∀ x y, eLpNorm (fun ω => K ((x,y),ω)) n P ≤
        ENNReal.ofReal (D*ρ⁻¹^4*Real.exp (-(γ*(dist x y/ρ))))) →
      let Z (ω : Ω) := physicalKernelSourceCellPairing (fun p ↦ (K p).re) ψ S ω / ((ρ/r)^4*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧ (∫ ω, |Z ω|^n ∂P) ≤ (B₀*b*D)^n := by
  obtain ⟨A,hA,hCell⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  let a := (1+(16+1)/γ)^16
  refine ⟨A*a,by dsimp only [a]; positivity,?_⟩
  intro Ω _ P _ ρ r D b w _ hρ hr hD hb hw K hK ψ S hS hSVolume hψ n hn hPt Z
  let b' := b/ρ^2
  let w' := (ρ/r)^2*w
  let D' := ρ^2*D
  have hb' : 0 ≤ b' := by dsimp only [b']; positivity
  have hw' : 0 < w' := by dsimp only [w']; positivity
  have hD' : 0 ≤ D' := by dsimp only [D']; positivity
  have hψ' (x : UnitTorus) (hx : x ∈ S) (y : UnitTorus) : ‖ψ (x,y)‖ ≤ (b'/r^2)*w' := by
    refine (hψ x hx y).trans_eq ?_
    dsimp only [b',w']
    field_simp [hρ.ne',hr.ne']
    <;> ring
  have hP (x y : UnitTorus) :=
    integral_abs_physicalKernelScaleEnvelope_pow_le_of_complex_eLpNorm P
      hρ hD' hγ hn K hK x y (by
        refine (hPt x y).trans_eq (congrArg ENNReal.ofReal ?_)
        dsimp only [D']
        rw [inv_pow,inv_pow]
        field_simp [hρ.ne']
        <;> ring)
  obtain ⟨hI,hLe⟩ := hCell P hρ hr hb' hw' (fun p => (K p).re) (Complex.continuous_re.measurable.comp hK)
    ψ S hS hSVolume hψ' (show 0 ≤ a*D' by dsimp only [a]; positivity) hn hP
  have hNorm : (ρ/r)^2*w' = (ρ/r)^4*w := by dsimp only [w']; ring
  rw [hNorm] at hI hLe
  refine ⟨hI,hLe.trans_eq ?_⟩
  congr 1
  dsimp only [b',D']
  field_simp [hρ.ne']
  <;> ring

set_option maxHeartbeats 1750000 in
theorem UnitTorusMollifier.exists_integral_initialMarkedSourceCell_gaussian_pow_le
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
      ∀ {b w : ℝ}, 0 ≤ b → 0 < w → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^4)*w) →
      ∀ n : ℕ,
      let ρ := c*ε
      let hρ := mul_pos hc hε
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Q (p : (UnitTorus × UnitTorus) × Ω) := (physicalInitialMarkedCorrectionKernel hm hρ ht U p).re
      let Z (ω : Ω) := physicalKernelSourceCellPairing Q ψ S ω/((ρ/r)^4*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧
        (∫ ω, |Z ω|^n ∂P) ≤ (B₀*b*(coupling strength ε+ρ^2*|counterterm|)*Real.sqrt n)^n := by
  obtain ⟨C,γ,hC,hγ,hQ⟩ := φ.exists_initialPhysicalMarkedKernel_gaussian_eLpNorm hm hδ hδsmall hα hc
  obtain ⟨A,hA,hCell⟩ := exists_integral_markedSourceCell_pow_le_of_kernel_moments hγ
  refine ⟨A*C,by positivity,?_⟩
  intro Ω _ P _ W B ε strength counterterm r hB hε hs hε₁ hClear hSize hTerm h₁ hπ hTime hr _
    ψ S hS hSVolume b w hb hw hψ n ρ hρ ht U Q Z
  by_cases hn : n=0
  · simp [hn]
  let K' := physicalInitialMarkedCorrectionKernel hm hρ ht U
  let β := coupling strength ε+ρ^2*|counterterm|
  let D := C*β*Real.sqrt n
  have hD : 0 ≤ D := by
    dsimp only [D,β]
    have : 0 ≤ coupling strength ε := div_nonneg hs.le (Real.sqrt_nonneg _)
    positivity
  have hPt (x y : UnitTorus) : eLpNorm (fun ω => K' ((x,y),ω)) n P ≤
      ENNReal.ofReal (D*ρ⁻¹^4*Real.exp (-(γ*(dist x y/ρ)))) := by
    have h : eLpNorm (fun ω => K' ((x,y),ω)) n P ≤ ENNReal.ofReal
        (C*ρ⁻¹^4*(coupling strength ε+ρ^2*|counterterm|)*Real.sqrt n*Real.exp (-(γ*(dist x y/ρ)))) :=
      hQ W hB hε hs hε₁ hClear hSize hTerm h₁ hπ hTime x y n (Nat.pos_of_ne_zero hn)
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [D,β]
    ring
  have hFinal : Integrable (fun ω ↦ |Z ω|^n) P ∧ (∫ ω, |Z ω|^n ∂P) ≤ (A*b*D)^n :=
    hCell P hρ hr hD hb hw K' (measurable_physicalInitialMarkedCorrectionKernel hm hρ ht U)
      ψ S hS hSVolume hψ (Nat.pos_of_ne_zero hn) hPt
  exact ⟨hFinal.1,hFinal.2.trans_eq (by dsimp only [D,β]; ring)⟩

end FixedMass
