import FixedMass.PhysicalJumpSourceCellMoments

/-! The inverse-fourth marked jump gives a literal tested source-cell
coefficient of fourth order in the relative radius. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedLastJumpKernel {Ω : Type*} [MeasurableSpace Ω] {m ρ t : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U₀ U₁ : ScreeningPotentialSection Ω) (z : (UnitTorus × UnitTorus) × Ω) : ℂ :=
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  physicalHeatSmoothedKernel ht (effectiveMarked K (U₁.operator z.2)) z.1-
    physicalHeatSmoothedKernel ht (effectiveMarked K (U₀.operator z.2)) z.1

set_option maxHeartbeats 850000 in
theorem measurable_physicalMarkedLastJumpKernel {Ω : Type*} [MeasurableSpace Ω] {m ρ t : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t) (U₀ U₁ : ScreeningPotentialSection Ω) :
    Measurable (physicalMarkedLastJumpKernel hm hρ ht U₀ U₁) := by
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let J (U : ScreeningPotentialSection Ω) (p : Ω) : UnitTorusOperator := effectiveMarked K (U.operator p)
  have hJ (U : ScreeningPotentialSection Ω) (f : UnitTorusL2) : Measurable (fun p ↦ J U p f) :=
    measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (ρ^2) hm (pow_pos hρ 2) f
  have hKernel (U : ScreeningPotentialSection Ω) : Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalHeatSmoothedKernel ht (J U p.2) p.1) := measurable_physicalHeatKernelField ht (J U) (hJ U)
  exact (hKernel U₁).sub (hKernel U₀)

theorem continuous_physicalMarkedLastJumpKernel {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U₀ U₁ : ScreeningPotentialSection Ω) (p : Ω) :
    Continuous (fun z ↦ (physicalMarkedLastJumpKernel hm hρ ht U₀ U₁ (z,p)).re) := by
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let J (U : ScreeningPotentialSection Ω) := effectiveMarked K (U.operator p)
  exact Complex.continuous_re.comp
    ((continuous_physicalHeatSmoothedKernel ht (J U₁)).sub (continuous_physicalHeatSmoothedKernel ht (J U₀)))

set_option maxHeartbeats 2600000 in
theorem exists_integral_physicalMarkedLastJumpSourceCell_pow_le
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {N n : ℕ} (hN₀ : 0 < N) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L r : ℝ}, 1 ≤ L → 0 < r →
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      [Fact (0 < (1 : ℝ)/ρ)] →
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ ρ →
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator ω)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ {a w : ℝ}, 0 ≤ a → 0 < w → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (a/r^4)*w) →
      ∀ p : ℕ, let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
      let X (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalKernelSourceCellPairing (fun z ↦ (Q z).re) ψ S ω/((ρ/r)^4*w)
      Integrable (fun ω ↦ |X ω|^p) μ ∧ (∫ ω, |X ω|^p ∂μ) ≤ (C*a*(p : ℝ)/L)^p := by
  obtain ⟨D,γ,hD,hγ,hKernel⟩ := exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le hm hδ hα hB hd
  obtain ⟨C₀,hC₀,hCell⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  let A := (1+(16+1)/γ)^16
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C₀*A*D,by positivity,?_⟩
  intro Ω _ P _ N n hN₀ U q L r hL hr ρ hρ _ hWidth hSmall hδ' hρ₁ hπ hTime hNlo hNhi
    hRare μ U₀ U₁ hGap₀ hGap₁ ψ S hS hSVolume a w ha hw hψ p ht Q X
  by_cases hp : p = 0
  · simp [hp]
  have hp₀ : 0 < p := Nat.pos_of_ne_zero hp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let b := D*ρ^2*(p : ℝ)/L
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hQ : Measurable Q := measurable_physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
  have hPt (x y : UnitTorus) : eLpNorm (fun ω ↦ Q ((x,y),ω)) p μ ≤
      ENNReal.ofReal (b*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ)))) := by
    let V (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := Q ((x,y),ω)
    let e := b*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ)))
    have he : 0 ≤ e := by dsimp only [e]; positivity
    obtain ⟨hI,hLe⟩ := (hKernel P hN₀ U q hL hWidth hSmall hδ' hρ₁ hπ hTime hNlo hNhi
      hRare hGap₀ hGap₁ x y p hp₀).2
    have h : (∫ ω, ‖V ω‖^p ∂μ) ≤ e^p := hLe.trans_eq (by
      dsimp only [e,b]
      rw [neg_mul]
      congr 1
      field_simp [hρ.ne',hL₀.ne']
      ring)
    rw [← eLpNorm_norm]
    exact (eLpNorm_nonneg_nat_le_iff μ (fun _ ↦ norm_nonneg _) he hp₀ hI).2 h
  have hM (x y : UnitTorus) := integral_abs_physicalKernelScaleEnvelope_pow_le_of_complex_eLpNorm
    μ hρ hb hγ hp₀ Q hQ x y (hPt x y)
  let a' := a/ρ^2
  let w' := (ρ/r)^2*w
  have ha' : 0 ≤ a' := by dsimp only [a']; positivity
  have hw' : 0 < w' := by dsimp only [w']; positivity
  have hψ' (x : UnitTorus) (hx : x ∈ S) (y : UnitTorus) : ‖ψ (x,y)‖ ≤ (a'/r^2)*w' := by
    refine (hψ x hx y).trans_eq ?_
    dsimp only [a',w']
    field_simp [hρ.ne',hr.ne']
    ring
  obtain ⟨hI,hLe⟩ := hCell μ hρ hr ha' hw' _ (Complex.continuous_re.measurable.comp hQ)
    ψ S hS hSVolume hψ' (mul_nonneg hA hb) hp₀ hM
  have hNorm : (ρ/r)^2*w' = (ρ/r)^4*w := by dsimp only [w']; ring
  rw [hNorm] at hI hLe
  refine ⟨hI,hLe.trans_eq ?_⟩
  dsimp only [b,a']
  congr 1
  field_simp [hρ.ne',hL₀.ne']
  ring

end FixedMass
