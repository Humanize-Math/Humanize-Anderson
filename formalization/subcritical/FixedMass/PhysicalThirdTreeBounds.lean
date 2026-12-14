import FixedMass.PhysicalThirdTreeFlow
import FixedMass.CumulantWeightedTransport
import PAM4D.TaggedRawProfileCorrection
import PAM4D.TaggedThirdRawDuhamelBounded

/-! Uniform weighted bounds for the actual free third profile and
the derivative of its raw propagator. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalThirdTreeRawSum_norm_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (μ : Fin 3 → Bool → Measure (Fin 5 → UnitTorus)) [∀ q f, IsFiniteMeasure (μ q f)] :
    ordinaryCumulantNorm 3 r
      (fun z ↦ ∑ q : Fin 3, (
        compactRelativeMeasureSmoothing4 1 t (μ q false) (fun _ ↦ 1) z +
        compactRelativeMeasureSmoothing4 1 t (μ q true) (fun _ ↦ 1) z)) ≤
      ∑ q : Fin 3, ((r^2)⁻¹*(taggedThirdRawMoment4 r 8 t (μ q false) +
        taggedThirdRawMoment4 r 8 t (μ q true))) := by
  let Z := Fin 5 → UnitTorus
  let F (q : Fin 3) (f : Bool) (z : Z) := ∫ p,compactDiagonalProfile4 1 t (z-p) ∂μ q f
  let w := uvScaledExteriorWeight (n := 5) (L := 1) r 8
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  have hFI (q : Fin 3) (f : Bool) : Continuous (F q f) := by
    have hh := compactRelativeMeasureSmoothing4_continuous_constant ht (μ q f)
    simpa only [F,Function.comp_def,compactRelativeMeasureSmoothing4,mul_one,integral_complex_ofReal,
      Complex.ofReal_re] using Complex.continuous_re.comp hh
  have hF (q : Fin 3) (f : Bool) (z : Z) : 0 ≤ F q f z :=
    integral_nonneg fun _ ↦ compactDiagonalProfile4_nonneg 1 t _
  have hEq (q : Fin 3) (f : Bool) (z : Z) :
      compactRelativeMeasureSmoothing4 1 t (μ q f) (fun _ ↦ 1) z = (F q f z : ℂ) := by
    simp only [F,compactRelativeMeasureSmoothing4,mul_one,integral_complex_ofReal]
  have hAll (z : Z) : ‖∑ q : Fin 3, ((F q false z : ℂ)+(F q true z : ℂ))‖ =
      ∑ q : Fin 3, (F q false z+F q true z) := by
    have hc : (∑ q : Fin 3, ((F q false z : ℂ)+(F q true z : ℂ))) =
        ((∑ q : Fin 3, (F q false z+F q true z) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum,Complex.ofReal_add]
    rw [hc,Complex.norm_real,Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun q _ ↦ add_nonneg (hF q false z) (hF q true z)
  simp_rw [hEq]
  unfold ordinaryCumulantNorm scaledCumulantNorm taggedThirdRawMoment4
  simp only [Nat.cast_ofNat]
  norm_num only [show (4-2*(3:ℤ)) = -2 by decide,zpow_neg,zpow_ofNat]
  change (r^2)⁻¹ * (∫ z, w z*‖∑ q : Fin 3, ((F q false z : ℂ)+(F q true z : ℂ))‖) ≤ _
  simp_rw [hAll,Finset.mul_sum,mul_add]
  have hI (q : Fin 3) (f : Bool) : Integrable (fun z : Z ↦ w z*F q f z) := by
    exact ((uvScaledExteriorWeight_continuous r 8 1).mul (hFI q f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSum (q : Fin 3) : Integrable (fun z : Z ↦ w z*F q false z + w z*F q true z) :=
    (hI q false).add (hI q true)
  rw [integral_finset_sum Finset.univ (fun q _ ↦ hSum q),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [integral_add (hI q false) (hI q true)]
  exact le_of_eq (mul_add _ _ _)

theorem exists_physicalThirdTree_bounds {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r →
      ordinaryCumulantNorm 3 r (physicalThirdTreeProfile α r) +
        ordinaryCumulantNorm 3 r (physicalThirdTreeDerivativeAtHeat (α*r^2) (r^2)) ≤ C := by
  obtain ⟨C,hC,h⟩ := taggedFreeThirdRawMoments4_bound 8 hα
  refine ⟨6*C,mul_nonneg (by norm_num) hC,?_⟩
  intro r hr
  let μ (q : Fin 3) (f : Bool) := taggedFreeThirdRaw4 (L := 1) (r^2) q f
  let ν (q : Fin 3) (f : Bool) := taggedFreeThirdRawDerivative4 (L := 1) (r^2) q f
  letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (μ q f) := taggedFreeThirdRaw4_isFiniteMeasure (r^2) q f
  letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (ν q f) :=
    taggedFreeThirdRawDerivative4_isFiniteMeasure (sq_pos_of_pos hr) q f
  let t := α*r^2
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hB (q : Fin 3) (f : Bool) :
      (r^2)⁻¹*(taggedThirdRawMoment4 r 8 t (μ q f)+taggedThirdRawMoment4 r 8 t (ν q f)) ≤ C :=
    taggedThirdRawMoment4_normalize hr (h hr q f)
  refine (add_le_add (physicalThirdTreeRawSum_norm_le hr ht μ) (physicalThirdTreeRawSum_norm_le hr ht ν)).trans ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin 3, (C+C) := Finset.sum_le_sum fun q _ ↦ by
      have hh := add_le_add (hB q false) (hB q true)
      simpa only [mul_add,add_add_add_comm] using hh
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]; push_cast; ring

end FixedMass

