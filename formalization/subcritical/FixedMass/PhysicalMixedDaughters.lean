import FixedMass.PhysicalGeneratorSplit
import FixedMass.PhysicalHeatCumulantContinuous

/-! Physical hierarchy daughters whose surviving slots retain their
individual types, including a marked leg. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMixedUpwardSlots {Ω I : Type*} [Fintype I] (U : I → Ω → UnitTorusOperator)
    (A B : Ω → UnitTorusOperator) (i : I) :
    Option (Option {j : I // j ∈ hierarchyRemaining i}) → Ω → UnitTorusOperator
  | none => A
  | some none => B
  | some (some j) => U j.1

def physicalMixedUpwardDaughter {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (U : I → Ω → UnitTorusOperator) (A B : Ω → UnitTorusOperator) (i : I)
    (z : Option (Option (I × Bool)) → UnitTorus) : ℂ :=
  physicalHeatCumulant P ht (physicalMixedUpwardSlots U A B i) (z ∘ upwardEndpointEquiv i)

def physicalMixedBinarySlots {Ω J : Type*}
    (U : J → Ω → UnitTorusOperator) (A : Ω → UnitTorusOperator) : Option J → Ω → UnitTorusOperator
  | none => A
  | some j => U j

def physicalMixedBinaryDaughter {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (U : J → Ω → UnitTorusOperator) (A : Ω → UnitTorusOperator) (outer : Bool)
    (z : Option (Option (J × Bool)) → UnitTorus) : ℂ :=
  physicalHeatCumulant P ht (physicalMixedBinarySlots U A) (z ∘ binaryDaughterEndpointEquiv outer)

theorem continuous_physicalMixedUpwardDaughter {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (U : I → Ω → UnitTorusOperator) (A B : Ω → UnitTorusOperator) (i : I)
    (hU : ∀ j f, Measurable (fun ω => U j ω f)) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hB : ∀ f, Measurable (fun ω => B ω f))
    (hUb : ∀ j ω, ‖U j ω‖ ≤ M) (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
    Continuous (physicalMixedUpwardDaughter P ht U A B i) := by
  refine (continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun j => ?_) (fun j => ?_)).comp
    (continuous_pi fun j => continuous_apply (upwardEndpointEquiv i j))
  · rcases j with _ | (_ | j)
    · exact hA
    · exact hB
    · exact hU j.1
  · rcases j with _ | (_ | j)
    · exact hAb
    · exact hBb
    · exact hUb j.1

theorem continuous_physicalMixedBinaryDaughter {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (U : J → Ω → UnitTorusOperator) (A : Ω → UnitTorusOperator) (o : Bool)
    (hU : ∀ j f, Measurable (fun ω => U j ω f)) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hUb : ∀ j ω, ‖U j ω‖ ≤ M) (hAb : ∀ ω, ‖A ω‖ ≤ M) :
    Continuous (physicalMixedBinaryDaughter P ht U A o) := by
  refine (continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun j => ?_) (fun j => ?_)).comp
    (continuous_pi fun j => continuous_apply (binaryDaughterEndpointEquiv o j))
  · cases j with
    | none => exact hA
    | some j => exact hU j
  · cases j with
    | none => exact hAb
    | some j => exact hUb j

theorem physicalMixedUpwardDaughter_eq_twoRoot {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (U : I → Ω → UnitTorusOperator)
    (A B : Ω → UnitTorusOperator) (i : I) (x : I × Bool → UnitTorus) (u v : UnitTorus) :
    physicalMixedUpwardDaughter P ht U A B i (insertUpwardEndpoints x u v) =
      twoRootOrderedCumulant P
        (fun j ω => physicalHeatSmoothedKernel ht (U j ω) (x (j,false),x (j,true)))
        (fun ω => physicalHeatSmoothedKernel ht (A ω) (x (i,false),u))
        (fun ω => physicalHeatSmoothedKernel ht (B ω) (v,x (i,true))) (hierarchyRemaining i) := by
  unfold physicalMixedUpwardDaughter physicalHeatCumulant twoRootOrderedCumulant
  congr 1
  funext j ω
  rcases j with _ | (_ | j) <;> rfl

theorem physicalMixedBinaryDaughter_left_eq_oneRoot {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (U : I → Ω → UnitTorusOperator) (A : Ω → UnitTorusOperator)
    (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i) (x : I × Bool → UnitTorus) (u : UnitTorus) :
    physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ S} => U j.1) A false
      (unoptionEndpoints (x ∘ binaryExteriorEquiv i hS ∘ Sum.inl,u)) =
      oneRootOrderedCumulant P
        (fun j ω => physicalHeatSmoothedKernel ht (U j ω) (x (j,false),x (j,true)))
        (fun ω => physicalHeatSmoothedKernel ht (A ω) (x (i,false),u)) S := by
  unfold physicalMixedBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
  congr 1
  funext j ω
  cases j <;> rfl

theorem physicalMixedBinaryDaughter_right_eq_oneRoot {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (U : I → Ω → UnitTorusOperator) (B : Ω → UnitTorusOperator)
    (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i) (x : I × Bool → UnitTorus) (v : UnitTorus) :
    physicalMixedBinaryDaughter P ht (fun j : {k : I // k ∈ hierarchyRemaining i \ S} => U j.1) B true
      (unoptionEndpoints (x ∘ binaryExteriorEquiv i hS ∘ Sum.inr,v)) =
      oneRootOrderedCumulant P
        (fun j ω => physicalHeatSmoothedKernel ht (U j ω) (x (j,false),x (j,true)))
        (fun ω => physicalHeatSmoothedKernel ht (B ω) (v,x (i,true))) (hierarchyRemaining i \ S) := by
  unfold physicalMixedBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
  congr 1
  funext j ω
  cases j <;> rfl

end FixedMass
