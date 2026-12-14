import FixedMass.PhysicalCumulantMovingHeat
import PAM4D.WilsonNormContinuity

/-! Integrated norm measurability for projected kernels along a
measurable radius and exterior heat. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance cumulantProjectedMeasurabilityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem measurable_removeCumulantDiagonal_parameter {S : Type*} [MeasurableSpace S]
    {n : ℕ} (X : S → (Fin n → UnitTorus) → ℂ) (hX : Measurable (uncurry X))
    (t : S → ℝ) (ht : Measurable t) :
    Measurable (fun z : S × (Fin n → UnitTorus) ↦ removeCumulantDiagonal (t z.1) (X z.1) z.2) := by
  have hM : Measurable (fun s : S ↦ ∫ z,X s z) := hX.stronglyMeasurable.integral_prod_right'.measurable
  let w (z : S × (Fin n → UnitTorus)) : ℝ × (Fin n → UnitTorus) := (t z.1,z.2)
  have hw : Measurable w := (ht.comp measurable_fst).prodMk measurable_snd
  have hR : Measurable ((fun z : ℝ × (Fin n → UnitTorus) ↦ compactDiagonalProfile4 1 z.1 z.2) ∘ w) :=
    measurable_compactDiagonalProfile4_time.comp hw
  have hD : Measurable (fun z : S × (Fin n → UnitTorus) ↦
      (compactDiagonalProfile4 1 (t z.1) z.2 : ℂ)) := Complex.continuous_ofReal.measurable.comp hR
  exact hX.sub ((hM.comp measurable_fst).mul hD)

set_option maxHeartbeats 850000 in
theorem measurable_scaledCumulantNorm_parameter {S : Type*} [MeasurableSpace S]
    {n : ℕ} (X : S → (Fin n → UnitTorus) → ℂ) (hX : Measurable (uncurry X))
    (r : S → ℝ) (hr : Measurable r) (p : ℤ) :
    Measurable (fun s : S ↦ scaledCumulantNorm p (r s) (X s)) := by
  let Z := Fin n → UnitTorus
  have hDiam : Continuous (fun z : Z ↦ uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)) :=
    wilsonExteriorDiameter_continuous (L := 1) n
  have hW : Measurable (fun z : S × Z ↦ uvScaledExteriorWeight (r z.1) 8 z.2) :=
    (measurable_const.add ((hDiam.measurable.comp measurable_snd).div (hr.comp measurable_fst))).pow_const _
  let w (s : S) (z : Z) := uvScaledExteriorWeight (r s) 8 z*‖X s z‖
  have hI : Measurable (fun s ↦ ∫ z,w s z) := (hW.mul hX.norm).stronglyMeasurable.integral_prod_right'.measurable
  have hp : Measurable (fun s ↦ (r s)^p) := by
    cases p with
    | ofNat j => simpa only [zpow_natCast] using hr.pow_const j
    | negSucc j => simpa only [zpow_negSucc] using (hr.pow_const (j+1)).inv
  exact hp.mul hI

set_option maxHeartbeats 850000 in
theorem measurable_scaledProjectedCumulantNorm_parameter {S : Type*} [MeasurableSpace S]
    {n : ℕ} (X : S → (Fin n → UnitTorus) → ℂ) (hX : Measurable (uncurry X))
    (r t : S → ℝ) (hr : Measurable r) (ht : Measurable t) (p : ℤ) :
    Measurable (fun s ↦ scaledCumulantNorm p (r s) (removeCumulantDiagonal (t s) (X s))) :=
  measurable_scaledCumulantNorm_parameter _ (measurable_removeCumulantDiagonal_parameter X hX t ht) r hr p

end FixedMass
