import PAM4D.AnchoredDiagramProfile

open Finset MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def uvChainExteriorRest {K : Type*} (ℓ : K → ℕ) (root : K × Bool)
    (v : UVDiagramFreeVertex (Sum.inr root : UVChainVertex ℓ)) : Prop := v.1.isRight

instance uvChainExteriorRest_decidable {K : Type*} (ℓ : K → ℕ) (root : K × Bool) :
    DecidablePred (uvChainExteriorRest ℓ root) := fun _ => Bool.decEq _ _

def uvChainExteriorRest_equiv {K : Type*} (ℓ : K → ℕ) (root : K × Bool) :
    Subtype (uvChainExteriorRest ℓ root) ≃ {e : K × Bool // e ≠ root} where
  toFun := by
    rintro ⟨⟨v, hne⟩, hv⟩
    cases v with
    | inl a => simp [uvChainExteriorRest] at hv
    | inr e => exact ⟨e, fun h => hne (congrArg Sum.inr h)⟩
  invFun e := ⟨⟨Sum.inr e.1, fun h => e.2 (Sum.inr.inj h)⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨v, hne⟩, hv⟩
    cases v with
    | inl a => simp [uvChainExteriorRest] at hv
    | inr e => rfl
  right_inv := by rintro ⟨e, _⟩; rfl

def uvChainExteriorRest_order {K : Type*} [Fintype K] [DecidableEq K] (ℓ : K → ℕ) (root : K × Bool) :
    Fin (Fintype.card K * 2 - 1) ≃ Subtype (uvChainExteriorRest ℓ root) := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_congr (uvChainExteriorRest_equiv ℓ root),
    Fintype.card_subtype_compl (· = root), Fintype.card_subtype_eq, Fintype.card_prod]
  rfl

def uvActualPhysicalSignedProfile (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    {n k j : ℕ} (hk : 0 < k) (i : UVActualDiagramIndex n k j) (z : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  let ℓ := uvCompositionChainLength i.1.1
  let root : Fin i.1.1.length × Bool := (⟨0, i.1.2.symm ▸ hk⟩, false)
  let ord := (finCongr (by rw [Fintype.card_fin]; exact congrArg (fun a => a * 2 - 1) i.1.2.symm)).trans
    (uvChainExteriorRest_order ℓ root)
  uvOrderedAnchoredDiagramProfile (Sum.inr root) (uvChainExteriorRest ℓ root) ord (uvChainMandatoryEdges ℓ)
    (uvChainCovarianceEdges ℓ i.2.2.1) (uvChainEdgeKind ℓ) (physicalUVDiagramKernel4 L u m δ φ) z

theorem uvActualPhysicalSignedProfile_weighted_le (P : ℕ) {L κ : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hκ : 0 < κ) {u m : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re)
    (hm : 0 ≤ (m * u).re) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {n k j : ℕ} (hk : 0 < k)
    {i : UVActualDiagramIndex n k j} (hi : i ∈ uvActualConnectedDiagrams n hk j) :
    let F := uvActualPhysicalSignedProfile L u m δ φ hk i
    Integrable F ∧ Integrable (fun z => uvExteriorWeight P z * ‖F z‖) ∧
      uvWeightedL1 volume (uvExteriorWeight P) F ≤ (uvActualPhysicalDiagramMass P L u m δ φ hk i 0).toReal := by
  classical
  obtain ⟨C, hBound⟩ := physicalUnitChainWickDiagram_bound P hκ hφ hc
  have hConn := (mem_filter.mp hi).2
  have hDiagram := hBound hL hu hku hm hδ hδ₁ (uvCompositionChainLength i.1.1)
    (uvActualDiagramRoot hk i) i.2.2.2 hConn 0
  have hFinite := hDiagram.trans_lt ENNReal.coe_lt_top
  unfold uvActualPhysicalSignedProfile
  exact uvOrderedAnchoredDiagramProfile_integrable_weighted P _ _ _ _ _ _ _
    (physicalUVDiagramKernel4_measurable hL hu (hκ.trans_le hku) m δ hφ hc) hFinite

theorem uvWeightedL1_sum_mul_le {X I : Type*} [MeasureSpace X] (s : Finset I)
    (w : X → ℝ) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (a : I → ℂ) (F : I → X → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i)) (hWF : ∀ i ∈ s, Integrable (fun x => w x * ‖F i x‖)) :
    let S (x : X) := ∑ i ∈ s, a i * F i x
    Integrable S ∧ Integrable (fun x => w x * ‖S x‖) ∧
      uvWeightedL1 volume w S ≤ ∑ i ∈ s, ‖a i‖ * uvWeightedL1 volume w (F i) := by
  let S (x : X) := ∑ i ∈ s, a i * F i x
  let G (i : I) (x : X) := ‖a i‖ * (w x * ‖F i x‖)
  have hSI : Integrable S := integrable_finset_sum s (fun i hi => (hF i hi).const_mul _)
  have hGI : ∀ i ∈ s, Integrable (G i) := fun i hi => (hWF i hi).const_mul _
  have hSumI : Integrable (fun x => ∑ i ∈ s, G i x) := integrable_finset_sum s hGI
  have hPoint (x : X) : w x * ‖S x‖ ≤ ∑ i ∈ s, G i x := by
    have h := mul_le_mul_of_nonneg_left (norm_sum_le s (fun i => a i * F i x)) (hw₀ x)
    simp only [Finset.mul_sum, norm_mul] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    dsimp [G]
    ring
  have hWSI : Integrable (fun x => w x * ‖S x‖) := hSumI.mono'
    (hw.aestronglyMeasurable.mul hSI.aestronglyMeasurable.norm) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]
      exact hPoint x)
  refine ⟨hSI, hWSI, ?_⟩
  refine (integral_mono hWSI hSumI hPoint).trans_eq ?_
  rw [integral_finset_sum s hGI]
  simp only [G, integral_const_mul, uvWeightedL1]

/-- Compare the norm of the actual signed class with its counted absolute
    masses, allowing a distinct coefficient for every chain word. -/
theorem uvActualPhysicalSignedClass_weighted_le (P : ℕ) {L κ : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hκ : 0 < κ) {u m : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re)
    (hm : 0 ≤ (m * u).re) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {k j d : ℕ} (hk : 0 < k)
    {h q : ℝ} (a : UVActualDiagramIndex (2 * j + d) k j → ℂ)
    (ha : ∀ i ∈ uvActualConnectedDiagrams (2 * j + d) hk j, ‖a i‖ ≤ h ^ j * q ^ d) :
    let s := uvActualConnectedDiagrams (2 * j + d) hk j
    let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
    let S (z : Fin (k * 2 - 1) → PAMTorus L) := ∑ i ∈ s, a i * uvActualPhysicalSignedProfile L u m δ φ hk i z
    Integrable S ∧ Integrable (fun z => w z * ‖S z‖) ∧
      uvWeightedL1 volume w S ≤ ∑ i ∈ s,
        (uvActualPhysicalDiagramMass P L u m δ φ hk i 0).toReal * h ^ j * q ^ d := by
  let s := uvActualConnectedDiagrams (2 * j + d) hk j
  let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
  let F := uvActualPhysicalSignedProfile L u m δ φ (n := 2 * j + d) (j := j) hk
  have hTerms (i : UVActualDiagramIndex (2 * j + d) k j) (hi : i ∈ s) :=
    uvActualPhysicalSignedProfile_weighted_le P hL hκ hu hku hm hδ hδ₁ hφ hc hk hi
  have hw₀ (z : Fin (k * 2 - 1) → PAMTorus L) : 0 ≤ w z :=
    zero_le_one.trans (uvExteriorWeight_one_le P z)
  obtain ⟨hSI, hWSI, hBound⟩ := uvWeightedL1_sum_mul_le s w (uvExteriorWeight_continuous P L).measurable
    hw₀ a F (fun i hi => (hTerms i hi).1) (fun i hi => (hTerms i hi).2.1)
  refine ⟨hSI, hWSI, hBound.trans ?_⟩
  apply sum_le_sum
  intro i hi
  have hMass := (hTerms i hi).2.2
  have hMass₀ := ENNReal.toReal_nonneg (a := uvActualPhysicalDiagramMass P L u m δ φ hk i 0)
  calc
    _ ≤ ‖a i‖ * (uvActualPhysicalDiagramMass P L u m δ φ hk i 0).toReal :=
      mul_le_mul_of_nonneg_left hMass (norm_nonneg _)
    _ ≤ (h ^ j * q ^ d) * (uvActualPhysicalDiagramMass P L u m δ φ hk i 0).toReal :=
      mul_le_mul_of_nonneg_right (ha i hi) hMass₀
    _ = _ := by ring

def uvActualPhysicalSignedClass (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ) (φ : Coordinates 4 → ℝ)
    {k j d : ℕ} (hk : 0 < k) (a : UVActualDiagramIndex (2 * j + d) k j → ℂ)
    (z : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ i ∈ uvActualConnectedDiagrams (2 * j + d) hk j, a i * uvActualPhysicalSignedProfile L u m δ φ hk i z

/-- Sum every surviving connected class at the polynomial cutoff. -/
def uvActualPhysicalSignedCutoffProfile (L : ℝ) [Fact (0 < L)] (u m : ℂ) (δ : ℝ)
    (φ : Coordinates 4 → ℝ) (M : ℕ) {k : ℕ} (hk : 0 < k)
    (a : ∀ j d, UVActualDiagramIndex (2 * j + d) k j → ℂ)
    (z : Fin (k * 2 - 1) → PAMTorus L) : ℂ :=
  ∑ j ∈ (range (M / 2 - (k - 1) + 1)).filter (fun j => 2 * (k - 1 + j) ≤ M),
    ∑ d ∈ (range (M / 2 + 1)).filter (fun d => 2 * (k - 1 + j) + 2 * d ≤ M),
      uvActualPhysicalSignedClass L u m δ φ (j := k - 1 + j) (d := d) hk (a (k - 1 + j) d) z

theorem uvActualPhysicalSignedCutoffProfile_weighted_le (P : ℕ) {L κ : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hκ : 0 < κ) {u m : ℂ} (hu : ‖u‖ = 1) (hku : κ ≤ u.re)
    (hm : 0 ≤ (m * u).re) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (M : ℕ) {k : ℕ} (hk : 0 < k)
    {h q : ℝ} (a : ∀ j d, UVActualDiagramIndex (2 * j + d) k j → ℂ)
    (ha : ∀ j d, ∀ i ∈ uvActualConnectedDiagrams (2 * j + d) hk j, ‖a j d i‖ ≤ h ^ j * q ^ d) :
    let F := uvActualPhysicalSignedCutoffProfile L u m δ φ M hk a
    let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
    Integrable F ∧ Integrable (fun z => w z * ‖F z‖) ∧
      uvWeightedL1 volume w F ≤ uvActualPhysicalCutoffMass P L u m δ φ h q M hk 0 := by
  let w := uvExteriorWeight P (n := k * 2 - 1) (L := L)
  let s := (range (M / 2 - (k - 1) + 1)).filter (fun j => 2 * (k - 1 + j) ≤ M)
  let t (j : ℕ) := (range (M / 2 + 1)).filter (fun d => 2 * (k - 1 + j) + 2 * d ≤ M)
  let F (j d : ℕ) := uvActualPhysicalSignedClass L u m δ φ (j := k - 1 + j) (d := d) hk (a (k - 1 + j) d)
  let G (j : ℕ) (z : Fin (k * 2 - 1) → PAMTorus L) := ∑ d ∈ t j, F j d z
  have hw : Measurable w := (uvExteriorWeight_continuous P L).measurable
  have hw₀ (z : Fin (k * 2 - 1) → PAMTorus L) : 0 ≤ w z :=
    zero_le_one.trans (uvExteriorWeight_one_le P z)
  have hTerms (j d : ℕ) := uvActualPhysicalSignedClass_weighted_le P hL hκ hu hku hm hδ hδ₁ hφ hc
    (j := k - 1 + j) (d := d) hk (a (k - 1 + j) d) (ha _ d)
  have hInner (j : ℕ) : Integrable (G j) ∧ Integrable (fun z => w z * ‖G j z‖) ∧
      uvWeightedL1 volume w (G j) ≤ ∑ d ∈ t j, uvWeightedL1 volume w (F j d) := by
    simpa only [one_mul, norm_one] using uvWeightedL1_sum_mul_le (t j) w hw hw₀ (fun _ => 1) (F j)
      (fun d _ => (hTerms j d).1) (fun d _ => (hTerms j d).2.1)
  have hOuter : Integrable (fun z => ∑ j ∈ s, G j z) ∧ Integrable (fun z => w z * ‖∑ j ∈ s, G j z‖) ∧
      uvWeightedL1 volume w (fun z => ∑ j ∈ s, G j z) ≤ ∑ j ∈ s, uvWeightedL1 volume w (G j) := by
    simpa only [one_mul, norm_one] using uvWeightedL1_sum_mul_le s w hw hw₀ (fun _ => 1) G
      (fun j _ => (hInner j).1) (fun j _ => (hInner j).2.1)
  refine ⟨hOuter.1, hOuter.2.1, hOuter.2.2.trans ?_⟩
  apply sum_le_sum
  intro j _
  refine (hInner j).2.2.trans ?_
  exact sum_le_sum fun d _ => (hTerms j d).2.2

theorem uvActualPhysicalSignedCutoffProfile_bound (P : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {u m : ℂ} {δ : ℝ},
      1 ≤ L → ‖u‖ = 1 → κ ≤ u.re → 0 ≤ (m * u).re → 0 < δ → δ ≤ 1 →
      ∀ {h q : ℝ}, 0 ≤ h → 0 ≤ q → ∀ {M k : ℕ} (hk : 2 ≤ k),
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1 / 2 → C * q ≤ 1 / 2 →
      ∀ (a : ∀ j d, UVActualDiagramIndex (2 * j + d) k j → ℂ),
      (∀ j d, ∀ i ∈ uvActualConnectedDiagrams (2 * j + d) (by omega : 0 < k) j,
        ‖a j d i‖ ≤ h ^ j * q ^ d) →
      uvWeightedL1 volume (uvExteriorWeight P) (uvActualPhysicalSignedCutoffProfile L u m δ φ M (by omega) a) ≤
        (8 * C ^ 4) ^ k * (k.factorial : ℝ) * h ^ (k - 1) := by
  obtain ⟨C, hC, hCut⟩ := uvActualPhysicalCutoffMass_bound P hκ hφ hc
  refine ⟨C, hC, ?_⟩
  intro L hL u m δ hL₁ hu hku hm hδ hδ₁ h q hh hq M k hk hGaussian hBare a ha
  exact (uvActualPhysicalSignedCutoffProfile_weighted_le P hL₁ hκ hu hku hm hδ hδ₁ hφ hc M
    (by omega) a ha).2.2.trans (hCut hL₁ hu hku hm hδ hδ₁ hh hq hk hGaussian hBare 0)

end PAM4D
