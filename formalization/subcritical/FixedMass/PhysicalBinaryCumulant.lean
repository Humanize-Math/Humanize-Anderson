import FixedMass.PhysicalUpwardCumulant

/-! Identification of a physical binary daughter product with its
weighted endpoint contraction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def binaryExteriorIndex {I : Type*} [Fintype I] (i : I) (S : Finset I) :
    Option ({j : I // j ∈ S} × Bool) ⊕ Option ({j : I // j ∈ hierarchyRemaining i \ S} × Bool) → I × Bool
  | Sum.inl none => (i,false)
  | Sum.inr none => (i,true)
  | Sum.inl (some (j,b)) => (j.1,b)
  | Sum.inr (some (j,b)) => (j.1,b)

private def binaryExteriorIndexInv {I : Type*} [Fintype I] (i : I) (S : Finset I) (p : I × Bool) :
    Option ({j : I // j ∈ S} × Bool) ⊕ Option ({j : I // j ∈ hierarchyRemaining i \ S} × Bool) :=
  if h : p.1 = i then if p.2 then Sum.inr none else Sum.inl none
  else if g : p.1 ∈ S then Sum.inl (some (⟨p.1,g⟩,p.2))
  else Sum.inr (some (⟨p.1,by simp [hierarchyRemaining,h,g]⟩,p.2))

def binaryExteriorEquiv {I : Type*} [Fintype I] (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i) :
    Option ({j : I // j ∈ S} × Bool) ⊕ Option ({j : I // j ∈ hierarchyRemaining i \ S} × Bool) ≃ I × Bool where
  toFun := binaryExteriorIndex i S
  invFun := binaryExteriorIndexInv i S
  left_inv := by
    rintro ((_ | ⟨j,b⟩) | (_ | ⟨j,b⟩))
    · simp [binaryExteriorIndex,binaryExteriorIndexInv]
    · have h := (Finset.mem_erase.mp (hS j.2)).1
      simp [binaryExteriorIndex,binaryExteriorIndexInv,h,j.2]
    · simp [binaryExteriorIndex,binaryExteriorIndexInv]
    · obtain ⟨hj,hjS⟩ := Finset.mem_sdiff.mp j.2
      have h := (Finset.mem_erase.mp hj).1
      simp [binaryExteriorIndex,binaryExteriorIndexInv,h,hjS]
  right_inv := by
    rintro ⟨j,b⟩
    by_cases h : j = i
    · subst j
      cases b <;> simp [binaryExteriorIndex,binaryExteriorIndexInv]
    · by_cases g : j ∈ S
      · simp [binaryExteriorIndex,binaryExteriorIndexInv,h,g]
      · simp [binaryExteriorIndex,binaryExteriorIndexInv,h,g]

private def binaryDaughterIndex {J : Type*} (outer : Bool) :
    Option J × Bool → Option (Option (J × Bool))
  | (none,b) => if b = outer then some none else none
  | (some j,b) => some (some (j,b))

private def binaryDaughterIndexInv {J : Type*} (outer : Bool) :
    Option (Option (J × Bool)) → Option J × Bool
  | none => (none,!outer)
  | some none => (none,outer)
  | some (some (j,b)) => (some j,b)

def binaryDaughterEndpointEquiv {J : Type*} (outer : Bool) :
    Option J × Bool ≃ Option (Option (J × Bool)) where
  toFun := binaryDaughterIndex outer
  invFun := binaryDaughterIndexInv outer
  left_inv := by
    rintro ⟨(_ | j),b⟩
    · cases b <;> cases outer <;> rfl
    · rfl
  right_inv := by
    rintro (_ | (_ | ⟨j,b⟩))
    · cases outer <;> rfl
    · cases outer <;> rfl
    · rfl

theorem oneRootOrderedCumulant_mul_left {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) (X : I → Ω → ℂ) (L : Ω → ℂ) (S : Finset I) (a : ℂ) :
    oneRootOrderedCumulant P X (fun ω ↦ a*L ω) S = a*oneRootOrderedCumulant P X L S := by
  let c (j : Option {i : I // i ∈ S}) : ℂ := j.elim a (fun _ ↦ 1)
  let Y (j : Option {i : I // i ∈ S}) := j.elim L (fun i ↦ X i.1)
  have hEq : (fun j : Option {i : I // i ∈ S} ↦ j.elim (fun ω ↦ a*L ω) (fun i ↦ X i.1)) =
      fun j ω ↦ c j * Y j ω := by
    funext j ω
    cases j <;> simp [c,Y]
  have hC : (∏ j, c j) = a := by rw [Fintype.prod_option]; simp [c]
  unfold oneRootOrderedCumulant
  rw [hEq,uvOrderedCumulant_mul_slots,hC]

def physicalBinaryDaughter {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (P : Measure Ω)
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (outer : Bool)
    (z : Option (Option (J × Bool)) → UnitTorus) : ℂ :=
  physicalHeatCumulant P ht (fun _ : Option J ↦ V) (z ∘ binaryDaughterEndpointEquiv outer)

theorem physicalBinaryDaughter_measurable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsFiniteMeasure P] {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (outer : Bool) :
    Measurable (physicalBinaryDaughter (J := J) P ht V outer) :=
  (measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)).comp
    (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (binaryDaughterEndpointEquiv outer j))

set_option maxHeartbeats 850000 in
theorem endpointBinarySource_physicalBinaryDaughter_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (i : I)
    {S : Finset I} (hS : S ⊆ hierarchyRemaining i) (H : UnitTorus → ℂ) (x : I × Bool → UnitTorus) :
    let X (j : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (j,false),x (j,true))
    let L (u : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (x (i,false),u)
    let R (v : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (v,x (i,true))
    endpointBinarySource (physicalBinaryDaughter P ht V false) (physicalBinaryDaughter P ht V true)
      H (x ∘ binaryExteriorEquiv i hS) =
      ∫ z : UnitTorus × UnitTorus,
        oneRootOrderedCumulant P X (fun ω ↦ H (z.1-z.2)*L z.1 ω) S *
          oneRootOrderedCumulant P X (R z.2) (hierarchyRemaining i \ S) := by
  intro X L R
  unfold endpointBinarySource
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    let x' := x ∘ binaryExteriorEquiv i hS
    change physicalBinaryDaughter P ht V false (unoptionEndpoints (x' ∘ Sum.inl,z.1)) *
        H (z.1-z.2) * physicalBinaryDaughter P ht V true (unoptionEndpoints (x' ∘ Sum.inr,z.2)) =
      oneRootOrderedCumulant P X (fun ω ↦ H (z.1-z.2)*L z.1 ω) S *
        oneRootOrderedCumulant P X (R z.2) (hierarchyRemaining i \ S)
    rw [oneRootOrderedCumulant_mul_left]
    have hL : physicalBinaryDaughter P ht V false (unoptionEndpoints (x' ∘ Sum.inl,z.1)) =
        oneRootOrderedCumulant P X (L z.1) S := by
      unfold physicalBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
      congr 1
      funext j ω
      cases j <;> rfl
    have hR : physicalBinaryDaughter P ht V true (unoptionEndpoints (x' ∘ Sum.inr,z.2)) =
        oneRootOrderedCumulant P X (R z.2) (hierarchyRemaining i \ S) := by
      unfold physicalBinaryDaughter physicalHeatCumulant oneRootOrderedCumulant
      congr 1
      funext j ω
      cases j <;> rfl
    rw [hL,hR,mul_comm (oneRootOrderedCumulant P X (L z.1) S)]

set_option maxHeartbeats 1300000 in
theorem exists_physicalBinaryCumulant_normalized_bound {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1/4) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
      [IsFiniteMeasure P] {m r M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator) (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i),
      (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let k := Fintype.card I
      let F := physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ S} ↦ V)
      let G := physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ hierarchyRemaining i \ S} ↦ V)
      (∀ a x, F (fun j ↦ a+x j) = F x) → (∀ a x, G (fun j ↦ a+x j) = G x) →
      aritySpatialScale r k * endpointAnchoredNorm r p
        (fun x ↦ endpointBinarySource (physicalBinaryDaughter P ht V false) (physicalBinaryDaughter P ht V true)
          (physicalResidualConnector m α (r^2)) (x ∘ binaryExteriorEquiv i hS)) ≤
      (ENNReal.ofReal C * (aritySpatialScale r (S.card+1) * endpointAnchoredNorm r p F)) *
        (aritySpatialScale r ((hierarchyRemaining i \ S).card+1) * endpointAnchoredNorm r p G) := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_binary hα.le hα₁ p
  obtain ⟨K,hK,hConnector⟩ := exists_physicalResidualConnector_bound hα.le hα₁ p
  refine ⟨C,hC,?_⟩
  intro Ω I _ _ P _ m r M hm hr hr₁ hM V i S hS hV hVB ht k F G hFS hGS
  let T := hierarchyRemaining i \ S
  let L : (Option (Option ({j : I // j ∈ S} × Bool)) → UnitTorus) → ℂ :=
    physicalBinaryDaughter P ht V false
  let R : (Option (Option ({j : I // j ∈ T} × Bool)) → UnitTorus) → ℂ :=
    physicalBinaryDaughter P ht V true
  let H := physicalResidualConnector m α (r^2)
  let EL := binaryDaughterEndpointEquiv (J := {j : I // j ∈ S}) false
  let ER := binaryDaughterEndpointEquiv (J := {j : I // j ∈ T}) true
  let E := binaryExteriorEquiv i hS
  have hLm : Measurable L := physicalBinaryDaughter_measurable P ht V hV false
  have hRm : Measurable R := physicalBinaryDaughter_measurable P ht V hV true
  have hHm : Measurable H := measurable_physicalResidualConnector m α (r^2)
  have hLS (a : UnitTorus) (z : Option (Option ({j : I // j ∈ S} × Bool)) → UnitTorus) :
      L (fun j ↦ a+z j) = L z := hFS a (z ∘ EL)
  have hRS (a : UnitTorus) (z : Option (Option ({j : I // j ∈ T} × Bool)) → UnitTorus) :
      R (fun j ↦ a+z j) = R z := hGS a (z ∘ ER)
  have hLm' : Measurable F := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  have hRm' : Measurable G := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  have hLN : endpointAnchoredNorm r p L = endpointAnchoredNorm r p F :=
    endpointAnchoredNorm_reindex none EL.symm r p F hLm' hFS
  have hRN : endpointAnchoredNorm r p R = endpointAnchoredNorm r p G :=
    endpointAnchoredNorm_reindex none ER.symm r p G hRm' hGS
  have hQN : endpointAnchoredNorm r p (fun x ↦ endpointBinarySource L R H (x ∘ E)) =
      endpointAnchoredNorm r p (endpointBinarySource L R H) :=
    endpointAnchoredNorm_reindex (i,false) E.symm r p (endpointBinarySource L R H)
      (endpointBinarySource_measurable L R H hLm hRm hHm)
      (fun a z ↦ endpointBinarySource_stationary L R H hLS hRS a z)
  obtain ⟨A,hAb⟩ := (physicalHeatCumulant_measurable_bounded P ht hM
    (fun _ : Option {j : I // j ∈ S} ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB)).2
  obtain ⟨B,hBb⟩ := (physicalHeatCumulant_measurable_bounded P ht hM
    (fun _ : Option {j : I // j ∈ T} ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB)).2
  have hA : 0 ≤ A := (norm_nonneg _).trans (hAb (fun _ ↦ 0))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBb (fun _ ↦ 0))
  have hHb (z : UnitTorus) : ‖H z‖ ≤ K*r⁻¹^2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ofReal_norm_eq_enorm]
    exact (hConnector hm hr hr₁).1 z
  have hI (x : Option ({j : I // j ∈ S} × Bool) → UnitTorus)
      (y : Option ({j : I // j ∈ T} × Bool) → UnitTorus) :
      Integrable (fun z : UnitTorus × UnitTorus ↦
        L (unoptionEndpoints (x,z.1))*H (z.1-z.2)*R (unoptionEndpoints (y,z.2)))
          ((volume : Measure UnitTorus).prod volume) := by
    have hMeas : Measurable (fun z : UnitTorus × UnitTorus ↦
        L (unoptionEndpoints (x,z.1))*H (z.1-z.2)*R (unoptionEndpoints (y,z.2))) :=
      ((hLm.comp (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_fst))).mul
        (hHm.comp (measurable_fst.sub measurable_snd))).mul
          (hRm.comp (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_snd)))
    refine (integrable_const (A*(K*r⁻¹^2)*B)).mono' hMeas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hAb _) (hHb _) (norm_nonneg _) hA) (hBb _) (norm_nonneg _)
      (mul_nonneg hA (by positivity))
  have hArity : S.card+1+(T.card+1) = k+1 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hS
    have hR : (hierarchyRemaining i).card = k-1 := by simp [hierarchyRemaining,k]
    have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨i⟩
    change T.card+S.card = _ at hCard
    omega
  change aritySpatialScale r k * endpointAnchoredNorm r p (fun x ↦ endpointBinarySource L R H (x ∘ E)) ≤ _
  rw [hQN,← hLN,← hRN]
  exact h (none : Option ({j : I // j ∈ S} × Bool)) hArity hm hr hr₁ L R hLm hRm hLS hRS hI

end FixedMass
