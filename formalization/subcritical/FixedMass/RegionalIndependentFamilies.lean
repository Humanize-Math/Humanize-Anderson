import FixedMass.RegionalPoissonGaussian

/-! Joint independence of separated regions with distinct observation types
and distinct candidate regions at every radius. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

private theorem iIndepFun_of_indepFun_finset
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : J → Type*} [∀ i, MeasurableSpace (Y i)] (f : ∀ i, Ω → Y i)
    (h : ∀ (s : Finset J) (i : J), i ∉ s →
      IndepFun (f i) (fun p (j : s) ↦ f j.1 p) P) : iIndepFun f P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s Z hZ
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    let B : Set (∀ j : t, Y j.1) := univ.pi (fun j ↦ Z j.1)
    have hB : MeasurableSet B := MeasurableSet.univ_pi
      (fun j ↦ hZ j.1 (Finset.mem_insert_of_mem j.2))
    have hPreimage : (fun p (j : t) ↦ f j.1 p) ⁻¹' B = ⋂ j ∈ t, f j ⁻¹' Z j := by
      ext p
      simp [B, Set.mem_pi, Subtype.forall]
    have hMul := (h t i hi).measure_inter_preimage_eq_mul
      (Z i) B (hZ i (Finset.mem_insert_self i t)) hB
    rw [hPreimage] at hMul
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, hMul,
      ih (fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))]

/-- Every collection of pairwise separated regional Gaussian and marked
Poisson data is jointly independent. At each scale the candidate regions
may be chosen independently of the radii used for the Gaussian regions. -/
theorem whiteNoise_markedCandidateSchedule_disjoint_family
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {I : J → Type*} (f : ∀ j, I j → RealTorusL2)
    (A : J → Set UnitTorus) (hA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hf : ∀ j i, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A j → f j i x = 0)
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : J → Fin n → Set UnitTorus) (hC : ∀ j k, MeasurableSet (C j k))
    (hDis : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k)) :
    iIndepFun
      (fun j (p : Ω × (Fin n → UnitTorusCandidate)) ↦
        ((fun i ↦ W.evaluate (f j i) p.1),
          (fun k ↦ restrictCandidates (C j k ×ˢ univ) (p.2 k))))
      (physicalScreeningProductLaw P L q) := by
  apply iIndepFun_of_indepFun_finset
  intro t j hj
  have hNe (i : t) : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
  let A' := ⋃ i : t, A i.1
  let C' (k : Fin n) := ⋃ i : t, C i.1 k
  have hAA' : Disjoint (A j) A' := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact disjoint_left.mp (hA (hNe i)) hx hi
  have hCC' (k : Fin n) : Disjoint (C j k) (C' k) := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact disjoint_left.mp (hDis (hNe i) k) hx hi
  have hC'Meas (k : Fin n) : MeasurableSet (C' k) :=
    MeasurableSet.iUnion fun i : t ↦ hC i.1 k
  let g (i : Σ l : t, I l.1) : RealTorusL2 := f i.1.1 i.2
  have hg (i : Σ l : t, I l.1) : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ A' → g i x = 0 :=
    (hf i.1.1 i.2).mono fun _ hz hNot ↦ hz (fun hx ↦ hNot (mem_iUnion.mpr ⟨i.1,hx⟩))
  have h := whiteNoise_markedCandidateSchedule_disjoint_regions W hAA' (f j) g (hf j) hg
    L q (C j) C' (hC j) hC'Meas hCC'
  let F (p : ((Σ l : t, I l.1) → ℝ) × (Fin n → UnitTorusCandidate))
      (i : t) : (I i.1 → ℝ) × (Fin n → UnitTorusCandidate) :=
    (fun a ↦ p.1 ⟨i,a⟩, fun k ↦ restrictCandidates (C i.1 k ×ˢ univ) (p.2 k))
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦
    (measurable_pi_lambda _ fun a ↦
      (measurable_pi_apply (⟨i,a⟩ : Σ l : t, I l.1)).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun k ↦ (measurable_restrictCandidates
        ((hC i.1 k).prod MeasurableSet.univ)).comp ((measurable_pi_apply k).comp measurable_snd))
  convert h.comp measurable_id hF using 1
  funext p i
  apply Prod.ext
  · rfl
  · funext k
    exact (restrictCandidates_of_subset
      (show C i.1 k ×ˢ (univ : Set ℝ) ⊆ C' k ×ˢ univ from
        fun z hz ↦ ⟨mem_iUnion.mpr ⟨i,hz.1⟩,hz.2⟩) (p.2 k)).symm

end FixedMass
