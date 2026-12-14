import FixedMass.RarePhysicalOuterTest

/-! A normalized pair of compact chart tests meets the uniform physical
residual bound at every earlier time in the actual nonlinear telescope. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance rarePhysicalOuterResidualUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_rarePhysicalOuterResidual_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ B ≥ 1, ∀ (L : ℝ) [Fact (0 < L)] {f k : Coordinates 4 → ℝ}
      (hf : Continuous f) (hk : Continuous k) (hFc : HasCompactSupport f) (hKc : HasCompactSupport k)
      (hFs : tsupport f ⊆ rareCenteredOpenCell L) (hKs : tsupport k ⊆ rareCenteredOpenCell L)
      {A E s t v : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
      (hF : ∀ x, (1+‖x‖)^12*‖f x‖ ≤ A) (hK : ∀ x, (1+‖x‖)^12*‖k x‖ ≤ E)
      (hs : s-v ∈ Icc 0 (D*(L⁻¹)^2)) (ht : t-v ∈ Icc 0 (D*(L⁻¹)^2))
      (x y : UnitTorus),
      ‖physicalResidualTensorTest (fun _ : Unit ↦ 1)
        (fun _ ↦ rarePhysicalOuterTest L hf hFc hFs) (fun _ ↦ rarePhysicalOuterTest L hk hKc hKs)
        (fun _ ↦ s) (fun _ ↦ t) v (x,y)‖ ≤
        (B*A*E/(L⁻¹)^2)*coarsePolynomialWeight L⁻¹ x := by
  obtain ⟨B,hB,hTest⟩ := exists_physicalResidualTensorTest_weighted_bound hD
  refine ⟨B,hB,?_⟩
  intro L _ f k hf hk hFc hKc hFs hKs A E s t v hA hE hF hK hs ht x y
  have hr : 0 < L⁻¹ := inv_pos.mpr (Fact.out : 0 < L)
  have h := hTest hr (fun _ : Unit ↦ 1) (fun _ ↦ A) (fun _ ↦ E)
    (fun _ ↦ rarePhysicalOuterTest L hf hFc hFs) (fun _ ↦ rarePhysicalOuterTest L hk hKc hKs)
    (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ hA) (fun _ ↦ hE)
    (fun _ ↦ rarePhysicalOuterTest_weighted_bound L hf hFc hFs hF)
    (fun _ ↦ rarePhysicalOuterTest_weighted_bound L hk hKc hKs hK)
    (fun _ ↦ hs) (fun _ ↦ ht) x y
  simpa only [Fintype.sum_unique,abs_one,one_mul,mul_assoc] using h

end FixedMass
