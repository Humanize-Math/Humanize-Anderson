import FixedMass.PhysicalInitialCovarianceProfile
import FixedMass.PhysicalInitialMeanProjection
import FixedMass.PhysicalOrdinaryScheduleCumulant
import FixedMass.PhysicalCumulantTransport
import FixedMass.CumulantNormAlgebra

/-! Projected microscopic cumulants at the common output radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalInitialProjectedAtOutputUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2000000 in
theorem exists_physicalInitialProjectedAtOutput_le {α : ℝ} (hα : 0 < α)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r ε B δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hε : 0 < ε) (hB : 0 ≤ B) (hδ : 0 < δ)
      (strength counterterm L : ℝ) (q : Fin 0 → ScreeningRadius) {R : ℝ} (hrR : r ≤ R),
      let hR := hr.trans_le hrR
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' := physicalScreeningOnProduct m hm U q
      let F (z : Fin (2*k-1) → UnitTorus) :=
        physicalOrdinaryScheduleCumulant (r₀ := r) P hm (mul_pos hα (sq_pos_of_pos hR)) U L q k 0 (Fin.cons 0 z ∘ e)
      let F₀ (z : Fin (2*k-1) → UnitTorus) :=
        physicalOrdinaryScheduleCumulant (r₀ := r) P hm (mul_pos hα (sq_pos_of_pos hr)) U L q k 0 (Fin.cons 0 z ∘ e)
      (∀ ω, physicalScreeningGapAt m hm hr δ (U'.operator ω)) →
      ordinaryCumulantNorm k R (removeCumulantDiagonal (α*R^2) F) ≤
        C*((r/R)^2*(R/r)^(4-2*(k : ℤ)))*ordinaryCumulantNorm k r (removeCumulantDiagonal (α*r^2) F₀) := by
  obtain ⟨D,hD,hTransport⟩ := physicalRelativeCumulant_projected_scaleTransport_uniform hα (2*k-1)
  let C := max 1 D
  refine ⟨C,zero_le_one.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ φ W m r ε B δ hm hr hε hB hδ strength counterterm L q R hrR hR U U' F F₀ hGap
  let μ := physicalScreeningProductLaw P L q
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V (ω : Ω × (Fin 0 → UnitTorusCandidate)) := effectivePotential K (U'.operator ω)
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let hT := mul_pos hα (sq_pos_of_pos hR)
  have hK : Real.exp 0*r = r := by rw [Real.exp_zero,one_mul]
  have hEq {t : ℝ} (ht' : 0 < t) (z : Fin (2*k-1) → UnitTorus) :
      physicalOrdinaryScheduleCumulant (r₀ := r) P hm ht' U L q k 0 (Fin.cons 0 z ∘ e) =
        physicalRelativeCumulant μ ht' (fun _ : Fin k ↦ V) e z := by
    have h := physicalOrdinaryScheduleCumulant_eq_radius P hm hr ht' hr U L q k 0 hK
    exact congrFun h (Fin.cons 0 z ∘ e)
  have hF : F = physicalRelativeCumulant μ hT (fun _ : Fin k ↦ V) e := funext (hEq hT)
  have hF₀ : F₀ = physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V) e := funext (hEq ht)
  rw [hF,hF₀]
  let d := δ/r^2
  have hd : 0 < d := div_pos hδ (sq_pos_of_pos hr)
  let M := U'.bound+U'.bound^2*d⁻¹
  have hM : 0 ≤ M := add_nonneg U'.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hd.le))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U'.operator U'.bound_nonneg U'.operator_norm_le U'.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hVb (ω : Ω × (Fin 0 → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have hh := (effective_fields_norm_le hm (sq_pos_of_pos hr) hd _
      (U'.operator_inner_symmetric ω) (hGap ω)).1
    exact hh.trans (add_le_add (U'.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U'.operator_norm_le ω) 2) (inv_nonneg.mpr hd.le)))
  have hSta (v : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin k ↦ V) ((v+·) ∘ x) =
        physicalHeatCumulant μ ht (fun _ : Fin k ↦ V) x :=
    physicalEffectiveCumulant_translate ht φ W m (r^2) hm (pow_pos hr 2)
      hB hε strength counterterm L q (fun _ : Fin k ↦ false) x v
  have hEven (x : Fin (2*k-1) → UnitTorus) :
      physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V) e (-x) =
        physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V) e x := by
    have hx : Fin.cons (α := fun _ ↦ UnitTorus) 0 (-x) ∘ e = Neg.neg ∘ (Fin.cons 0 x ∘ e) := by
      funext i
      change Fin.cons (α := fun _ ↦ UnitTorus) 0 (-x) (e i) =
        -(Fin.cons (α := fun _ ↦ UnitTorus) 0 x (e i))
      cases e i using Fin.cases <;> simp only [Fin.cons_zero,neg_zero,Fin.cons_succ,Pi.neg_apply]
    unfold physicalRelativeCumulant
    rw [hx]
    exact physicalEffectiveCumulant_reflect ht φ W m (r^2) hm (pow_pos hr 2)
      hB hε strength counterterm L q (fun _ : Fin k ↦ false) (Fin.cons 0 x ∘ e)
  let q₀ := ordinaryCumulantNorm k r (removeCumulantDiagonal (α*r^2)
    (physicalRelativeCumulant μ ht (fun _ : Fin k ↦ V) e))
  have hq₀ : 0 ≤ q₀ := scaledCumulantNorm_nonneg hr _ _
  rcases hrR.lt_or_eq with hLt | hEq
  · have hh := hTransport μ hr hLt hM (fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hVb) e (4-2*(k : ℤ)) hSta hEven
    have hf : 0 ≤ (r/R)^2*(R/r)^(4-2*(k : ℤ)) :=
      mul_nonneg (sq_nonneg _) (zpow_nonneg (div_nonneg hR.le hr.le) _)
    refine hh.trans ?_
    change D*(r/R)^2*(R/r)^(4-2*(k : ℤ))*q₀ ≤ C*((r/R)^2*(R/r)^(4-2*(k : ℤ)))*q₀
    let w := (r/R)^2*(R/r)^(4-2*(k : ℤ))
    calc
      _ = D*(w*q₀) := by dsimp only [w]; ring
      _ ≤ C*(w*q₀) := mul_le_mul_of_nonneg_right (le_max_right 1 D) (mul_nonneg hf hq₀)
      _ = _ := (mul_assoc _ _ _).symm
  · subst R
    rw [div_self hr.ne',one_pow,one_zpow,mul_one,mul_one]
    exact le_mul_of_one_le_left hq₀ (le_max_left _ _)

end FixedMass
