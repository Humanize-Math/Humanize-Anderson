import FixedMass.PhysicalCumulantSplitFlow
import FixedMass.PhysicalCumulantMeasurability
import PAM4D.EndpointNormReindex

/-! Identification of a physical joined daughter with the endpoint
contraction used by the normalized weighted estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def upwardEndpointIndex {I : Type*} [Fintype I] (i : I) :
    Option (Option {j : I // j ∈ hierarchyRemaining i}) × Bool → Option (Option (I × Bool))
  | (none,false) => some (some (i,false))
  | (none,true) => some none
  | (some none,false) => none
  | (some none,true) => some (some (i,true))
  | (some (some j),b) => some (some (j.1,b))

private def upwardEndpointIndexInv {I : Type*} [Fintype I] (i : I) :
    Option (Option (I × Bool)) → Option (Option {j : I // j ∈ hierarchyRemaining i}) × Bool
  | none => (some none,false)
  | some none => (none,true)
  | some (some (j,b)) =>
      if h : j = i then ((if b then some none else none),b)
      else (some (some ⟨j,by simp [hierarchyRemaining,h]⟩),b)

def upwardEndpointEquiv {I : Type*} [Fintype I] (i : I) :
    Option (Option {j : I // j ∈ hierarchyRemaining i}) × Bool ≃ Option (Option (I × Bool)) where
  toFun := upwardEndpointIndex i
  invFun := upwardEndpointIndexInv i
  left_inv := by
    rintro ⟨(_ | (_ | j)),b⟩
    · cases b <;> simp [upwardEndpointIndex,upwardEndpointIndexInv]
    · cases b <;> simp [upwardEndpointIndex,upwardEndpointIndexInv]
    · have hj : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
      simp [upwardEndpointIndex,upwardEndpointIndexInv,hj]
  right_inv := by
    rintro (_ | (_ | ⟨j,b⟩))
    · rfl
    · rfl
    · by_cases h : j = i
      · subst j
        cases b <;> simp [upwardEndpointIndex,upwardEndpointIndexInv]
      · simp [upwardEndpointIndex,upwardEndpointIndexInv,h]

theorem twoRootOrderedCumulant_mul_left {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L R : Ω → ℂ) (S : Finset I) (a : ℂ) :
    twoRootOrderedCumulant P X (fun ω ↦ a*L ω) R S = a*twoRootOrderedCumulant P X L R S := by
  let c (j : Option (Option {i : I // i ∈ S})) : ℂ := j.elim a (fun _ ↦ 1)
  let Y (j : Option (Option {i : I // i ∈ S})) := j.elim L (fun k ↦ k.elim R (fun i ↦ X i.1))
  have hEq : (fun j : Option (Option {i : I // i ∈ S}) ↦
      j.elim (fun ω ↦ a*L ω) (fun k ↦ k.elim R (fun i ↦ X i.1))) = fun j ω ↦ c j * Y j ω := by
    funext j ω
    cases j <;> simp [c,Y]
  have hC : (∏ j, c j) = a := by rw [Fintype.prod_option]; simp [c]
  unfold twoRootOrderedCumulant
  rw [hEq,uvOrderedCumulant_mul_slots,hC]

def physicalUpwardDaughter {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (i : I)
    (z : Option (Option (I × Bool)) → UnitTorus) : ℂ :=
  physicalHeatCumulant P ht (fun _ : Option (Option {j : I // j ∈ hierarchyRemaining i}) ↦ V)
    (z ∘ upwardEndpointEquiv i)

theorem physicalUpwardDaughter_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (i : I) :
    Measurable (physicalUpwardDaughter P ht V i) :=
  (measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)).comp
    (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (upwardEndpointEquiv i j))

theorem endpointUpwardSource_physicalUpwardDaughter_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (i : I)
    (H : UnitTorus → ℂ) (x : I × Bool → UnitTorus) :
    let X (j : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
    let L (u : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (i,false),u)
    let R (v : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (v,x (i,true))
    endpointUpwardSource (physicalUpwardDaughter P ht V i) H x =
      ∫ z : UnitTorus × UnitTorus, twoRootOrderedCumulant P X
        (fun ω ↦ H (z.1-z.2)*L z.1 ω) (R z.2) (hierarchyRemaining i) := by
  intro X L R
  unfold endpointUpwardSource
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change H (z.1-z.2)*physicalUpwardDaughter P ht V i (insertUpwardEndpoints x z.1 z.2) =
      twoRootOrderedCumulant P X (fun ω ↦ H (z.1-z.2)*L z.1 ω) (R z.2) (hierarchyRemaining i)
    rw [twoRootOrderedCumulant_mul_left]
    apply congrArg (H (z.1-z.2) * ·)
    unfold physicalUpwardDaughter physicalHeatCumulant twoRootOrderedCumulant
    congr 1
    funext j ω
    rcases j with _ | (_ | j) <;> rfl

theorem exists_physicalUpwardCumulant_normalized_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
      [IsFiniteMeasure P] {m r : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (V : Ω → UnitTorusOperator) (i : I),
      (∀ f, Measurable (fun ω ↦ V ω f)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let k := Fintype.card I
      let F := physicalHeatCumulant P ht
        (fun _ : Option (Option {j : I // j ∈ hierarchyRemaining i}) ↦ V)
      (∀ a x, F (fun j ↦ a+x j) = F x) →
      aritySpatialScale r k * endpointAnchoredNorm r p
        (endpointUpwardSource (physicalUpwardDaughter P ht V i) (physicalResidualConnector m α (r^2))) ≤
      ENNReal.ofReal C * (aritySpatialScale r (k+1) * endpointAnchoredNorm r p F) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_upward hα.le hα₁ p
  refine ⟨C,hC,?_⟩
  intro Ω I _ _ P _ m r hm hr hr₁ V i hV ht k F hFS
  have hF : Measurable F := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  let e := upwardEndpointEquiv i
  have hNorm : endpointAnchoredNorm r p (physicalUpwardDaughter P ht V i) = endpointAnchoredNorm r p F :=
    endpointAnchoredNorm_reindex (none : Option (Option (I × Bool))) e.symm r p F hF hFS
  have hEq : aritySpatialScale r k * endpointAnchoredNorm r p
        (endpointUpwardSource (physicalUpwardDaughter P ht V i) (physicalResidualConnector m α (r^2))) ≤
      ENNReal.ofReal C * (aritySpatialScale r (k+1) *
        endpointAnchoredNorm r p (physicalUpwardDaughter P ht V i)) :=
    h (I := I × Bool) (i,false) k hm hr hr₁ (physicalUpwardDaughter P ht V i)
      (physicalUpwardDaughter_measurable P ht V hV i)
      (fun a z ↦ hFS a (z ∘ e))
  rwa [hNorm] at hEq

end FixedMass
