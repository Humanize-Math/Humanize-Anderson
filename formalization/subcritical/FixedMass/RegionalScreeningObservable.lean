import FixedMass.RegionalScreeningReconstruction
import FixedMass.RegionalIndependentFamilies
import FixedMass.ScreeningGapMeasurability
import FixedMass.RegionalProductAverage

/-! Pull back intermediate observables from the independent inside/outside
representation to the actual screened sample. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem regionalProductAverage_pullback
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Ω → A} {O : Ω → B}
    (hI : Measurable I) (hO : Measurable O) (hInd : IndepFun I O μ)
    {F : A × B → ℝ} (hF : Measurable F) {H : Ω → ℝ}
    (hEq : H =ᵐ[μ] fun p ↦ F (I p,O p))
    (hInt : Integrable F ((μ.map I).prod (μ.map O)))
    {d : ℝ} (hD : ∀ᵐ p ∂(μ.map I).prod (μ.map O),
      |F p - regionalProductAverage (μ.map O) F p.1| ≤ d) :
    let G := regionalProductAverage (μ.map O) F ∘ I
    Measurable G ∧ (∀ s : Set A, MeasurableSet s →
      (∫ p in I ⁻¹' s, G p ∂μ) = ∫ p in I ⁻¹' s, H p ∂μ) ∧
      ∀ᵐ p ∂μ, |H p - G p| ≤ d := by
  intro G
  letI : IsProbabilityMeasure (μ.map I) := isProbabilityMeasure_map hI.aemeasurable
  letI : IsProbabilityMeasure (μ.map O) := isProbabilityMeasure_map hO.aemeasurable
  let J := fun p ↦ (I p,O p)
  have hJ : Measurable J := hI.prodMk hO
  have hLaw : μ.map J = (μ.map I).prod (μ.map O) :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp hInd
  have hG := measurable_regionalProductAverage (ν := μ.map O) F hF
  refine ⟨hG.comp hI,?_,?_⟩
  · intro s hs
    change (∫ p in I ⁻¹' s, regionalProductAverage (μ.map O) F (I p) ∂μ) = _
    rw [← setIntegral_map hs hG.aestronglyMeasurable hI.aemeasurable,
      setIntegral_regionalProductAverage F hInt s,← hLaw,
      setIntegral_map (hs.preimage measurable_fst) hF.aestronglyMeasurable hJ.aemeasurable]
    exact integral_congr_ae (ae_restrict_of_ae hEq.symm)
  · have hSet : MeasurableSet {p : A × B | |F p - regionalProductAverage (μ.map O) F p.1| ≤ d} :=
      measurableSet_le (hF.sub (hG.comp measurable_fst)).abs measurable_const
    have h := (ae_map_iff hJ.aemeasurable hSet).mp (hLaw.symm ▸ hD)
    filter_upwards [h,hEq] with p hp h' using h' ▸ hp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

theorem iIndepFun_screeningRegionalInput_family {I : Type*}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : I → Set UnitTorus) [∀ i, Nonempty (E i)]
    (A : I → Set UnitTorus) (hA : ∀ i, MeasurableSet (A i))
    (hDisA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (L : ℝ) (q : Fin n → ScreeningRadius) (C : I → Fin n → Set UnitTorus)
    (hC : ∀ i j, MeasurableSet (C i j))
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k)) :
    iIndepFun (fun i ↦ screeningRegionalInput φ W hε (E i) (A i) (hA i) (C i))
      (physicalScreeningProductLaw P L q) :=
  whiteNoise_markedCandidateSchedule_disjoint_family W
    (fun i ↦ screeningRegionalProbe φ hε (E i) (A i) (hA i)) A hDisA
    (fun i ↦ screeningRegionalProbe_zero_outside φ hε (E i) (A i) (hA i))
    L q C hC hDisC

/-- The complete arrays of retained cell data in separated boxes are
independent. Cells within one box can have overlapping input regions. -/
theorem iIndepFun_screeningRegionalInput_grouped {J : Type*} {I : J → Type*}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (E : ∀ j, I j → Set UnitTorus) [∀ j i, Nonempty (E j i)]
    (A : ∀ j, I j → Set UnitTorus) (hA : ∀ j i, MeasurableSet (A j i))
    (A' : J → Set UnitTorus) (hSubA : ∀ j i, A j i ⊆ A' j)
    (hDisA : Pairwise fun i j ↦ Disjoint (A' i) (A' j))
    (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : ∀ j, I j → Fin n → Set UnitTorus) (hC : ∀ j i k, MeasurableSet (C j i k))
    (C' : J → Fin n → Set UnitTorus) (hC' : ∀ j k, MeasurableSet (C' j k))
    (hSubC : ∀ j i k, C j i k ⊆ C' j k)
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C' i k) (C' j k)) :
    iIndepFun (fun j p i ↦ screeningRegionalInput φ W hε (E j i) (A j i) (hA j i) (C j i) p)
      (physicalScreeningProductLaw P L q) := by
  let T (j : J) := ((Σ _ : I j, ℕ ⊕ ℕ) → ℝ) × (Fin n → UnitTorusCandidate)
  let f (j : J) (v : Σ _ : I j, ℕ ⊕ ℕ) :=
    screeningRegionalProbe φ hε (E j v.1) (A j v.1) (hA j v.1) v.2
  have hf (j : J) (v : Σ _ : I j, ℕ ⊕ ℕ) :
      ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A' j → f j v x = 0 :=
    (screeningRegionalProbe_zero_outside φ hε (E j v.1) (A j v.1) (hA j v.1) v.2).mono
      (fun _ hx hOut ↦ hx (fun hIn ↦ hOut (hSubA j v.1 hIn)))
  have h := whiteNoise_markedCandidateSchedule_disjoint_family W f A' hDisA hf L q C' hC' hDisC
  let g (j : J) (p : T j) (i : I j) : ScreeningRegionalInput n :=
    (fun u ↦ p.1 ⟨i,u⟩,fun k ↦ restrictCandidates (C j i k ×ˢ univ) (p.2 k))
  have hg (j : J) : Measurable (g j) := by
    apply measurable_pi_lambda
    intro i
    refine (measurable_pi_lambda _ fun u ↦ (measurable_pi_apply
      (⟨i,u⟩ : Σ _ : I j, ℕ ⊕ ℕ)).comp measurable_fst).prodMk ?_
    exact measurable_pi_lambda _ fun k ↦ (measurable_restrictCandidates
      ((hC j i k).prod MeasurableSet.univ)).comp ((measurable_pi_apply k).comp measurable_snd)
  convert h.comp g hg using 1
  funext j p i
  apply Prod.ext
  · rfl
  · funext k
    exact (restrictCandidates_of_subset
      (show C j i k ×ˢ (univ : Set ℝ) ⊆ C' j k ×ˢ univ from
        fun u hu ↦ ⟨hSubC j i k hu.1,hu.2⟩) (p.2 k)).symm

omit [IsProbabilityMeasure P] in
theorem physicalScreening_operator_eq_reconstruction (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i)) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      U.operator p = V.operator (screeningRegionalInput φ W hε E A hA C p,
        screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ) p) := by
  intro U V
  filter_upwards [physicalScreening_eq_reconstruction φ W m hm hB hε strength counterterm L q E A hA C hC]
    with p hp
  let p' := (screeningRegionalInput φ W hε E A hA C p,
    screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ) p)
  ext f : 1
  apply Lp.ext
  filter_upwards [U.operator_coe p f,V.operator_coe p' f] with x h₁ h₂
  rw [h₁,h₂,hp x]

theorem physicalRegionalScreeningReconstruction_ae_gap (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r δ B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (E : Set UnitTorus) [Nonempty E] (A : Set UnitTorus) (hA : MeasurableSet A)
    (C : Fin n → Set UnitTorus) (hC : ∀ i, MeasurableSet (C i))
    (hg :
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm hr δ (U.operator p)) :
    let μ := physicalScreeningProductLaw P L q
    let μ₀ := μ.map (screeningRegionalInput φ W hε E A hA C)
    let μ₁ := μ.map (screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ))
    let V := physicalRegionalScreeningReconstruction m hm hB strength ε counterterm q C hC
    ∀ᵐ p ∂μ₀.prod μ₁, physicalScreeningGapAt m hm hr δ (V.operator p) := by
  intro μ μ₀ μ₁ V
  let I := screeningRegionalInput φ W hε E A hA C
  let O := screeningRegionalInput φ W hε E Aᶜ hA.compl (fun i ↦ (C i)ᶜ)
  have hI : Measurable I := measurable_screeningRegionalInput φ W hε E A hA C hC
  have hO : Measurable O := measurable_screeningRegionalInput φ W hε E Aᶜ hA.compl _ (fun i ↦ (hC i).compl)
  have hLaw : μ.map (fun p ↦ (I p,O p)) = μ₀.prod μ₁ :=
    (indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hO.aemeasurable).mp
      (indepFun_screeningRegionalInput_compl φ W hε E A hA L q C hC)
  rw [← hLaw, ae_map_iff (hI.prodMk hO).aemeasurable (measurableSet_physicalScreeningGapAt hm hr V)]
  filter_upwards [hg,physicalScreening_operator_eq_reconstruction φ W m hm hB hε strength counterterm L q E A hA C hC]
    with p hp he
  exact he ▸ hp

end FixedMass
