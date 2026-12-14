import FixedMass.StationaryMeanRelativeConvolution
import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalArityProfile

/-! Identification of the singleton-by-singleton binary part of the
physical mean source with its relative-coordinate convolution. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) meanBinaryFinDecEq : DecidableEq (Fin 1) := Classical.decEq _

def physicalMeanEndpointOrder : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv := by
    intro j
    fin_cases j <;> rfl

private theorem physicalBinaryDaughter_empty_eq_mean {Ω J : Type} [MeasurableSpace Ω]
    [Fintype J] [IsEmpty J] (P : Measure Ω) {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (o : Bool) (x : Option (Option (J × Bool)) → UnitTorus) :
    physicalBinaryDaughter P ht V o x =
      ∫ ω,physicalHeatSmoothedKernel ht (V ω)
        (x (if o then none else some none),x (if o then some none else none)) ∂P := by
  let e : Fin 1 ≃ Option J := ((Fintype.equivFin (Option J)).trans (finCongr (by simp))).symm
  let X (i : Option J) (ω : Ω) :=
    physicalHeatSmoothedKernel ht (V ω) (x (binaryDaughterEndpointEquiv o (i,false)),
      x (binaryDaughterEndpointEquiv o (i,true)))
  change uvOrderedCumulant P X = _
  rw [← uvOrderedCumulant_reindex (P := P) e X,uvOrderedCumulant_fin_one]
  have h : e 0 = none := Subsingleton.elim _ _
  simp only [Function.comp_apply,X,h]
  cases o <;> rfl

set_option maxHeartbeats 850000 in
theorem physicalMeanBinarySource_eq_relativeConvolution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (H : UnitTorus → ℂ) (hH : Continuous H) (hHE : ∀ z, H (-z) = H z)
    (q : Fin 1) (S : (hierarchyRemaining q).powerset) (y : Fin 1 → UnitTorus) :
    let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P
    let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 y ∘ physicalMeanEndpointOrder
    Continuous F → (∀ a z, F (a+z.1,a+z.2) = F z) →
    endpointBinarySource (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ S.1}) P ht V false)
      (physicalBinaryDaughter (J := {j : Fin 1 // j ∈ hierarchyRemaining q \ S.1}) P ht V true)
      H (x ∘ binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)) =
      relativeKernelConvolution (relativeKernelConvolution (meanRelativeKernel F) (fun z ↦ H (z 0)))
        (meanRelativeKernel F) y := by
  intro F x hF hFS
  let J := {j : Fin 1 // j ∈ S.1}
  let J' := {j : Fin 1 // j ∈ hierarchyRemaining q \ S.1}
  have hNo (j : Fin 1) : j ∉ hierarchyRemaining q := fun h ↦
    (Finset.mem_erase.mp h).1 (Subsingleton.elim j q)
  letI : IsEmpty J := ⟨fun j ↦ hNo j.1 (Finset.mem_powerset.mp S.2 j.2)⟩
  letI : IsEmpty J' := ⟨fun j ↦ hNo j.1 (Finset.mem_sdiff.mp j.2).1⟩
  let e := binaryExteriorEquiv q (Finset.mem_powerset.mp S.2)
  let z := x ∘ e
  rw [← stationaryMeanConnector_eq_relativeKernelConvolution F F H hF hF hH hFS hHE y]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  let l := unoptionEndpoints (z ∘ Sum.inl,p.1)
  let r := unoptionEndpoints (z ∘ Sum.inr,p.2)
  change physicalBinaryDaughter (J := J) P ht V false l*H (p.1-p.2)*
    physicalBinaryDaughter (J := J') P ht V true r = F (0,p.1)*H (p.1-p.2)*F (p.2,y 0)
  rw [physicalBinaryDaughter_empty_eq_mean,physicalBinaryDaughter_empty_eq_mean]
  rfl

end FixedMass
