import FixedMass.PhysicalMarkedMixedRemainderSplit
import FixedMass.PhysicalMarkedTreeClockBounds
import FixedMass.CumulantNormAlgebra
import PAM4D.TaggedProjectedIntegrability

/-! Continuity of the physical mixed channels and a finite weighted
triangle inequality used to add their bounds. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) markedMixedChannelContinuityFinDecEq : DecidableEq (Fin 2) := Classical.decEq _

private theorem continuous_physicalMixedChannel_anchor {I : Type*} (e : I ≃ Fin 4) :
    Continuous (fun z : Fin 3 → UnitTorus => Fin.cons 0 z ∘ e) := by
  apply continuous_pi
  intro j
  simp only [Function.comp_apply]
  cases e j using Fin.cases
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_physicalMarkedMixedUpwardAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V J A B : Ω → UnitTorusOperator) (K : UnitTorus → ℂ) (hK : Continuous K)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) (i : Fin 2) :
    Continuous (physicalMarkedMixedUpwardAt P ht V J A B K i) := by
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  have hU (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => U i ω f) := by
    fin_cases i
    · exact hJ f
    · exact hV f
  have hUb (i : Fin 2) (ω : Ω) : ‖U i ω‖ ≤ M := by
    fin_cases i
    · exact hJb ω
    · exact hVb ω
  have hF := continuous_physicalMixedUpwardDaughter P ht hM U A B i hU hA hB hUb hAb hBb
  exact (endpointUpwardSource_continuous4 _ K hF hK).comp (continuous_physicalMixedChannel_anchor coarseCovarianceOrder)

set_option maxHeartbeats 2200000 in
theorem continuous_physicalMarkedMixedBinaryAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (V J A B : Ω → UnitTorusOperator) (K : UnitTorus → ℂ) (hK : Continuous K)
    (hV : ∀ f, Measurable (fun ω => V ω f)) (hJ : ∀ f, Measurable (fun ω => J ω f))
    (hA : ∀ f, Measurable (fun ω => A ω f)) (hB : ∀ f, Measurable (fun ω => B ω f))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M)
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) (i : Fin 2)
    (S : (hierarchyRemaining i).powerset) :
    Continuous (physicalMarkedMixedBinaryAt P ht V J A B K i S) := by
  let U : Fin 2 → Ω → UnitTorusOperator := ![J,V]
  let I₁ := {k : Fin 2 // k ∈ S.1}
  let I₂ := {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1}
  let E := Option (I₁ × Bool) ⊕ Option (I₂ × Bool)
  let e := binaryExteriorEquiv i (Finset.mem_powerset.mp S.2)
  let F : (Option (Option (I₁ × Bool)) → UnitTorus) → ℂ :=
    physicalMixedBinaryDaughter P ht (fun j : I₁ => U j.1) A false
  let G : (Option (Option (I₂ × Bool)) → UnitTorus) → ℂ :=
    physicalMixedBinaryDaughter P ht (fun j : I₂ => U j.1) B true
  have hU (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => U i ω f) := by
    fin_cases i
    · exact hJ f
    · exact hV f
  have hUb (i : Fin 2) (ω : Ω) : ‖U i ω‖ ≤ M := by
    fin_cases i
    · exact hJb ω
    · exact hVb ω
  have hF : Continuous F := continuous_physicalMixedBinaryDaughter P ht hM
    (fun j : {k : Fin 2 // k ∈ S.1} => U j.1) A false
    (fun j => hU j.1) hA (fun j => hUb j.1) hAb
  have hG : Continuous G := continuous_physicalMixedBinaryDaughter P ht hM
    (fun j : {k : Fin 2 // k ∈ hierarchyRemaining i \ S.1} => U j.1) B true
    (fun j => hU j.1) hB (fun j => hUb j.1) hBb
  let g (z : Fin 3 → UnitTorus) : E → UnitTorus :=
    (Fin.cons (α := fun _ => UnitTorus) 0 z ∘ coarseCovarianceOrder) ∘ e
  have hg : Continuous g := continuous_physicalMixedChannel_anchor (e.trans coarseCovarianceOrder)
  change Continuous ((fun x : E → UnitTorus => endpointBinarySource F G K x) ∘ g)
  exact (endpointBinarySource_continuous4 F G K hF hG hK).comp hg

theorem continuous_physicalMarkedDiagonalAttachment {m α τ : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) (hτ : 0 < τ) (b j : ℂ) (markedFirst attachLeft : Bool) :
    Continuous (physicalMarkedDiagonalAttachment m α τ b j markedFirst attachLeft) := by
  let k (y : UnitTorus) := 2*τ*compactTorusHeat4 1 τ y
  have hk : Continuous k := continuous_const.mul (uvCompactTorusHeat4_continuous hτ)
  have hkI : Integrable k := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₀ (y : UnitTorus) : 0 ≤ k y := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  letI : IsFiniteMeasure (physicalMarkedMixedRawDerivative τ markedFirst attachLeft) :=
    physicalMarkedMixedDensity_isFiniteMeasure k hkI hk₀ markedFirst attachLeft
  have hEq := funext (physicalMarkedDiagonalAttachment_eq_treeDerivative (m := m) hα hα' hτ b j markedFirst attachLeft)
  rw [hEq]
  exact continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant
    (mul_pos hα hτ) (physicalMarkedMixedRawDerivative τ markedFirst attachLeft))

theorem ennreal_scaledCumulantNorm_finset_sum_le {I : Type*} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (p : ℤ) (S : Finset I) (F : I → (Fin n → UnitTorus) → ℂ) (hF : ∀ i ∈ S, Integrable (F i)) :
    ENNReal.ofReal (scaledCumulantNorm p r (fun x => ∑ i ∈ S,F i x)) ≤
      ∑ i ∈ S,ENNReal.ofReal (scaledCumulantNorm p r (F i)) := by
  induction S using Finset.induction_on with
  | empty => simp [scaledCumulantNorm]
  | @insert i S hi ih =>
    have hFi := hF i (Finset.mem_insert_self _ _)
    have hFS (j : I) (hj : j ∈ S) := hF j (Finset.mem_insert_of_mem hj)
    have hSI : Integrable (fun x => ∑ j ∈ S,F j x) := integrable_finset_sum _ hFS
    simp only [Finset.sum_insert hi]
    refine (ENNReal.ofReal_le_ofReal (scaledCumulantNorm_add_le hr p hFi hSI)).trans ?_
    rw [ENNReal.ofReal_add (scaledCumulantNorm_nonneg hr _ _) (scaledCumulantNorm_nonneg hr _ _)]
    exact add_le_add_left (ih hFS) _

end FixedMass
