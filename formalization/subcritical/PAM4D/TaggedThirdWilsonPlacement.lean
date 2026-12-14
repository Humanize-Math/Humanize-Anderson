import PAM4D.TaggedThirdBinaryCorrection
import PAM4D.TaggedDiagonalPhysical

/-!
# Coordinate identification of the six physical Wilson attachments
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedPlacementFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdLeftSlot4 (q : Fin 3) (flip : Bool) : Fin 3 :=
  if q = 0 then if flip then 2 else 1
  else if q = 1 then if flip then 2 else 0
  else if flip then 1 else 0

def taggedThirdRightSlot4 (q : Fin 3) (flip : Bool) : Fin 3 := taggedThirdLeftSlot4 q (!flip)

theorem taggedThirdLeftSlot4_ne (q : Fin 3) (flip : Bool) : taggedThirdLeftSlot4 q flip ≠ q := by
  fin_cases q <;> cases flip <;> norm_num [taggedThirdLeftSlot4,Fin.ext_iff]

theorem taggedThirdRightSlot4_ne (q : Fin 3) (flip : Bool) : taggedThirdRightSlot4 q flip ≠ q :=
  taggedThirdLeftSlot4_ne q (!flip)

theorem taggedThirdSlots_complement4 (q : Fin 3) (flip : Bool) :
    hierarchyRemaining q \ ({taggedThirdLeftSlot4 q flip} : Finset (Fin 3)) = {taggedThirdRightSlot4 q flip} := by
  ext i
  simp only [hierarchyRemaining,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_erase,Finset.mem_univ,and_true]
  fin_cases i <;> fin_cases q <;> cases flip <;> norm_num [taggedThirdLeftSlot4,taggedThirdRightSlot4,Fin.ext_iff]

def taggedThirdBinarySplit4 (q : Fin 3) (flip : Bool) : WilsonEndpointSplit q :=
  ⟨{taggedThirdLeftSlot4 q flip}, Finset.mem_powerset.mpr (by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_erase.mpr ⟨taggedThirdLeftSlot4_ne q flip,Finset.mem_univ _⟩)⟩

private theorem taggedThird_remaining2 (q : Fin 3) :
    hierarchyRemaining q = {taggedThirdLeftSlot4 q false,taggedThirdLeftSlot4 q true} := by
  ext i
  simp only [hierarchyRemaining,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_insert,Finset.mem_singleton]
  fin_cases i <;> fin_cases q <;> norm_num [taggedThirdLeftSlot4,Fin.ext_iff]

def taggedThirdBinary22PlacementEquiv4 (q : Fin 3) : Bool ≃ {B : WilsonEndpointSplit q // B.1.card = 1} :=
  Equiv.ofBijective (fun flip => ⟨taggedThirdBinarySplit4 q flip, Finset.card_singleton _⟩) ⟨by
    intro a b h
    have he := congrArg (fun x : {B : WilsonEndpointSplit q // B.1.card = 1} => x.1.1) h
    change ({taggedThirdLeftSlot4 q a} : Finset (Fin 3)) = {taggedThirdLeftSlot4 q b} at he
    have hSlots := Finset.singleton_injective he
    fin_cases q <;> cases a <;> cases b <;> norm_num [taggedThirdLeftSlot4,Fin.ext_iff] at hSlots ⊢,
    by
    intro B
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp B.2
    have hMem := Finset.mem_powerset.mp B.1.2 (hj.symm ▸ Finset.mem_singleton_self j)
    rw [taggedThird_remaining2 q] at hMem
    rcases (Finset.mem_insert.mp hMem) with h | h
    · refine ⟨false,Subtype.ext (Subtype.ext ?_)⟩
      change ({taggedThirdLeftSlot4 q false} : Finset (Fin 3)) = B.1.1
      rw [hj,h]
    · refine ⟨true,Subtype.ext (Subtype.ext ?_)⟩
      change ({taggedThirdLeftSlot4 q true} : Finset (Fin 3)) = B.1.1
      rw [hj,Finset.mem_singleton.mp h]⟩

def taggedThirdPortExteriorEquiv4 (A : Finset (Fin 3)) (j : Fin 3) (h : A = {j}) : Fin 3 ≃ WilsonBlockExterior A where
  toFun k := Fin.cases none (fun i => some (⟨j,h.symm ▸ Finset.mem_singleton_self j⟩,
    Fin.cases false (fun _ => true) i)) k
  invFun a := a.elim 0 (fun p => if p.2 then 2 else 1)
  left_inv := by intro k; fin_cases k <;> rfl
  right_inv := by
    rintro (_ | ⟨k,b⟩)
    · rfl
    · have hK : k.1 = j := Finset.mem_singleton.mp (h ▸ k.2)
      have hEq : k = ⟨j,h.symm ▸ Finset.mem_singleton_self j⟩ := Subtype.ext hK
      rw [hEq]
      cases b <;> rfl

def taggedThirdCompleteEndpointOrder4 : Fin 6 ≃ Fin 3 × Bool where
  toFun j := ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)] j
  invFun z := ![![0,1] (if z.2 then 1 else 0),![2,3] (if z.2 then 1 else 0),![4,5] (if z.2 then 1 else 0)] z.1
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by rintro ⟨i,b⟩; fin_cases i <;> cases b <;> rfl

set_option maxHeartbeats 1500000 in
private theorem taggedThirdWilsonExteriorCoords4 (q : Fin 3) (flip : Bool) (x : Fin 6 → T) :
    let B := taggedThirdBinarySplit4 q flip
    let e := wilsonBinaryExteriorIndex q B.1 (Finset.mem_powerset.mp B.2)
    let z := x ∘ taggedThirdCompleteEndpointOrder4.symm
    let l := taggedThirdPortExteriorEquiv4 B.1 (taggedThirdLeftSlot4 q flip) rfl
    let r := taggedThirdPortExteriorEquiv4 (hierarchyRemaining q \ B.1) (taggedThirdRightSlot4 q flip)
      (taggedThirdSlots_complement4 q flip)
    (((z ∘ e) ∘ Sum.inl) ∘ l = taggedThirdLeftExterior4 q flip x) ∧
      (((z ∘ e) ∘ Sum.inr) ∘ r = taggedThirdRightExterior4 q flip x) := by
  intro B e z l r
  have hl : ((z ∘ e) ∘ Sum.inl) ∘ l = ![z (q,false), z (taggedThirdLeftSlot4 q flip,false),
      z (taggedThirdLeftSlot4 q flip,true)] := by
    funext j
    fin_cases j <;> rfl
  have hr : ((z ∘ e) ∘ Sum.inr) ∘ r = ![z (q,true), z (taggedThirdRightSlot4 q flip,false),
      z (taggedThirdRightSlot4 q flip,true)] := by
    funext j
    fin_cases j <;> rfl
  rw [hl,hr]
  clear hl hr l r e B
  change ![x (taggedThirdCompleteEndpointOrder4.symm (q,false)),
      x (taggedThirdCompleteEndpointOrder4.symm (taggedThirdLeftSlot4 q flip,false)),
      x (taggedThirdCompleteEndpointOrder4.symm (taggedThirdLeftSlot4 q flip,true))] = taggedThirdLeftExterior4 q flip x ∧
    ![x (taggedThirdCompleteEndpointOrder4.symm (q,true)),
      x (taggedThirdCompleteEndpointOrder4.symm (taggedThirdRightSlot4 q flip,false)),
      x (taggedThirdCompleteEndpointOrder4.symm (taggedThirdRightSlot4 q flip,true))] = taggedThirdRightExterior4 q flip x
  constructor <;> fin_cases q <;> cases flip <;>
    norm_num [taggedThirdLeftSlot4,taggedThirdRightSlot4,taggedThirdCompleteEndpointOrder4,
      taggedThirdLeftExterior4,taggedThirdRightExterior4, Fin.ext_iff] <;> rfl

set_option maxHeartbeats 850000 in
theorem taggedThirdWilsonDiagonal4_eq_rawDerivative {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m a b : ℂ) (q : Fin 3) (flip : Bool) (z : Fin 5 → T) :
    let B := taggedThirdBinarySplit4 q flip
    let e := wilsonBinaryExteriorIndex q B.1 (Finset.mem_powerset.mp B.2)
    let x := Fin.cons (α := fun _ => T) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
    ∀ (eL : Fin 4 ≃ Option (WilsonBlockExterior B.1))
      (eR : Fin 4 ≃ Option (WilsonBlockExterior (hierarchyRemaining q \ B.1))),
    endpointBinarySource (taggedWilsonCovarianceDiagonal4 eL (δ*r^2) a)
        (taggedWilsonCovarianceDiagonal4 eR (δ*r^2) b) (taggedMixed22Head4 δ r m) (x ∘ e) =
      (a*b) * (Complex.exp (-m*(r^2:ℝ)) *
        compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRawDerivative4 (r^2) q flip) (fun _ => 1) z) := by
  intro B e x eL eR
  obtain ⟨hL,hR⟩ := taggedThirdWilsonExteriorCoords4 q flip (Fin.cons (α := fun _ => T) 0 z)
  have hD₁ (η : T) : taggedWilsonCovarianceDiagonal4 eL (δ*r^2) a (unoptionEndpoints ((x ∘ e) ∘ Sum.inl,η)) =
      a * taggedDiagonalDaughter4 (δ*r^2) (taggedThirdLeftExterior4 q flip (Fin.cons 0 z)) η := by
    rw [taggedWilsonCovarianceDiagonal4_at_port eL
      (taggedThirdPortExteriorEquiv4 B.1 (taggedThirdLeftSlot4 q flip) rfl),hL]
  have hD₂ (η : T) : taggedWilsonCovarianceDiagonal4 eR (δ*r^2) b (unoptionEndpoints ((x ∘ e) ∘ Sum.inr,η)) =
      b * taggedDiagonalDaughter4 (δ*r^2) (taggedThirdRightExterior4 q flip (Fin.cons 0 z)) η := by
    rw [taggedWilsonCovarianceDiagonal4_at_port eR (taggedThirdPortExteriorEquiv4 (hierarchyRemaining q \ B.1)
      (taggedThirdRightSlot4 q flip) (taggedThirdSlots_complement4 q flip)),hR]
  unfold endpointBinarySource
  simp_rw [hD₁, hD₂]
  have h := taggedDiagonalDaughters4_short_eq_rawDerivative (L := L) hδ hδh hr m q flip z
  simp only [compactRelativeMeasureSmoothing4,mul_one,integral_complex_ofReal,← h, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => by ring)

set_option maxHeartbeats 850000 in
/-- The diagonal-diagonal channel is the sum of the six physical
placements with the factors of the two assigned covariance daughters. -/
theorem taggedThirdWilsonDiagonal22_sum_eq_rawDerivative {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2) (hr : 0 < r)
    (m : Fin 3 → ℂ) (z : Fin 5 → T)
    (a b : (q : Fin 3) → {B : WilsonEndpointSplit q // B.1.card = 1} → ℂ)
    (left : (q : Fin 3) → (B : {B : WilsonEndpointSplit q // B.1.card = 1}) → Fin 4 ≃ Option (WilsonBlockExterior B.1.1))
    (right : (q : Fin 3) → (B : {B : WilsonEndpointSplit q // B.1.card = 1}) →
      Fin 4 ≃ Option (WilsonBlockExterior (hierarchyRemaining q \ B.1.1))) :
    let x := Fin.cons (α := fun _ => T) 0 z ∘ taggedThirdCompleteEndpointOrder4.symm
    let E (q : Fin 3) (B : {B : WilsonEndpointSplit q // B.1.card = 1}) :=
      wilsonBinaryExteriorIndex q B.1.1 (Finset.mem_powerset.mp B.1.2)
    (∑ q : Fin 3, ∑ B : WilsonEndpointSplit q, if hB : B.1.card = 1 then
      endpointBinarySource (taggedWilsonCovarianceDiagonal4 (left q ⟨B,hB⟩) (δ*r^2) (a q ⟨B,hB⟩))
        (taggedWilsonCovarianceDiagonal4 (right q ⟨B,hB⟩) (δ*r^2) (b q ⟨B,hB⟩))
        (taggedMixed22Head4 δ r (m q)) (x ∘ E q ⟨B,hB⟩) else 0) =
      ∑ q : Fin 3, ∑ f : Bool,
        let B := taggedThirdBinary22PlacementEquiv4 q f
        (a q B*b q B)*(Complex.exp (-(m q)*(r^2:ℝ)) *
          compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRawDerivative4 (r^2) q f) (fun _ => 1) z) := by
  intro x E
  apply Finset.sum_congr rfl
  intro q _
  let e := taggedThirdBinary22PlacementEquiv4 q
  let F (B : {B : WilsonEndpointSplit q // B.1.card = 1}) :=
    endpointBinarySource (taggedWilsonCovarianceDiagonal4 (left q B) (δ*r^2) (a q B))
      (taggedWilsonCovarianceDiagonal4 (right q B) (δ*r^2) (b q B)) (taggedMixed22Head4 δ r (m q)) (x ∘ E q B)
  change (∑ B : WilsonEndpointSplit q, if hB : B.1.card = 1 then F ⟨B,hB⟩ else 0) = _
  let S := (Finset.univ : Finset (WilsonEndpointSplit q)).filter (fun B => B.1.card = 1)
  have hc : (∑ B ∈ S, if hB : B.1.card = 1 then F ⟨B,hB⟩ else 0) =
      ∑ B : WilsonEndpointSplit q, if hB : B.1.card = 1 then F ⟨B,hB⟩ else 0 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro B _ hB
    have h : B.1.card ≠ 1 := fun h => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [dif_neg h]
  have he : (∑ B ∈ S, if hB : B.1.card = 1 then F ⟨B,hB⟩ else 0) = ∑ B, F B := by
    refine Finset.sum_bij' (fun B hB => ⟨B,(Finset.mem_filter.mp hB).2⟩) (fun B _ => B.1)
      (fun _ _ => Finset.mem_univ _) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun B hB => ?_)
    simp only [dif_pos (Finset.mem_filter.mp hB).2]
  rw [← hc, he, ← e.sum_comp F]
  apply Finset.sum_congr rfl
  intro f _
  exact taggedThirdWilsonDiagonal4_eq_rawDerivative hδ hδh hr (m q) (a q (e f)) (b q (e f)) q f z
    (left q (e f)) (right q (e f))

end PAM4D
