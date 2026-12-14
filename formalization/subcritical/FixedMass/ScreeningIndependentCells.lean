import FixedMass.RegionalIndependentFamilies
import FixedMass.ScreeningLocalLaw
import FixedMass.ScreeningRegionByScale

/-! Joint independence of the actual screening blocks in a colour class. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

variable {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The complete continuous microscopic sample and the marked restrictions
form an independent block for each region. The marked regions may vary
with the screening stage. -/
theorem iIndepFun_regionalScreeningInputs (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (z : J → UnitTorus) (M : J → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hDis : Pairwise fun i j ↦ Disjoint
      (Metric.closedBall (z i) (M i + ε * φ.radius))
      (Metric.closedBall (z j) (M j + ε * φ.radius)))
    {n : ℕ} (L : ℝ) (q : Fin n → ScreeningRadius)
    (C : J → Fin n → Set UnitTorus) (hC : ∀ j k, MeasurableSet (C j k))
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k)) :
    iIndepFun (fun j (p : Ω × (Fin n → UnitTorusCandidate)) ↦
      (φ.regionalSample W ε (Metric.closedBall (z j) (M j)) p.1,
        fun k ↦ restrictCandidates (C j k ×ˢ univ) (p.2 k)))
      (physicalScreeningProductLaw P L q) := by
  let E (j : J) := Metric.closedBall (z j) (M j)
  letI : ∀ j, Nonempty (E j) := fun j ↦ ⟨⟨z j,Metric.mem_closedBall_self (hM j)⟩⟩
  letI : ∀ j, CompactSpace (E j) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let f (j : J) (i : ℕ) := φ.test hε (TopologicalSpace.denseSeq (E j) i).1
  have hSupp (j : J) (i : ℕ) : ∀ᵐ x ∂(volume : Measure UnitTorus),
      x ∉ Metric.closedBall (z j) (M j + ε * φ.radius) → f j i x = 0 :=
    φ.test_zero_outside_enlargedBall hε (z j) (M j) (TopologicalSpace.denseSeq (E j) i).2
  have h := whiteNoise_markedCandidateSchedule_disjoint_family W f _ hDis hSupp L q C hC hDisC
  choose r hr hVersion using fun j ↦ φ.exists_regionalSample_from_dense_probes W hε (E j)
  have h' := h.comp (fun j ↦ Prod.map (r j) id) (fun j ↦ (hr j).prodMap measurable_id)
  apply h'.congr
  intro j
  have hLift : ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      r j (fun i ↦ W.evaluate (f j i) p.1) = φ.regionalSample W ε (E j) p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hVersion j)
  filter_upwards [hLift] with p hp
  exact Prod.ext hp rfl

/-- Every collection of cells with pairwise disjoint backward regions has
jointly independent screened potentials on its observation cells. -/
theorem iIndepFun_physicalScreeningOnProduct_localViews (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (z : J → UnitTorus) (R M : J → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hReach : ∀ j, R j + screeningScheduleInputReach q ≤ M j)
    (hDis : Pairwise fun i j ↦ Disjoint
      (Metric.closedBall (z i) (M i + ε * φ.radius))
      (Metric.closedBall (z j) (M j + ε * φ.radius)))
    (C : J → Fin n → Set UnitTorus) (hC : ∀ j k, MeasurableSet (C j k))
    (hCReach : ∀ j k, Metric.closedBall (z j) (R j + screeningScheduleCentreReach q k) ⊆ C j k)
    (hDisC : Pairwise fun i j ↦ ∀ k, Disjoint (C i k) (C j k)) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    iIndepFun (fun j p (x : Metric.closedBall (z j) (R j)) ↦ U.value (p,x.1))
      (physicalScreeningProductLaw P L q) := by
  have hNonneg : 0 ≤ screeningScheduleInputReach q :=
    Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg
  have hM (j : J) : 0 ≤ M j := (add_nonneg (hR j) hNonneg).trans (hReach j)
  let E (j : J) := Metric.closedBall (z j) (M j)
  letI : ∀ j, Nonempty (E j) := fun j ↦ ⟨⟨z j,Metric.mem_closedBall_self (hM j)⟩⟩
  letI : ∀ j, CompactSpace (E j) := fun _ ↦
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
    (φ.measurable_sample W ε)
  let V (j : J) := regionalClampedScreeningInitial hB strength ε counterterm (E j)
    Metric.isClosed_closedBall.measurableSet
  let F (j : J) (p : RegionalNoiseSample (E j) × (Fin n → UnitTorusCandidate))
      (x : Metric.closedBall (z j) (R j)) :=
    (physicalScreeningOnProduct m hm (V j) q).value (p,x.1)
  have hF (j : J) : Measurable (F j) :=
    measurable_pi_lambda _ fun x ↦ (physicalScreeningOnProduct m hm (V j) q).measurable_value.comp
      (measurable_id.prodMk (measurable_const (a := x.1)))
  have h := iIndepFun_regionalScreeningInputs φ W hε z M hM hDis L q C hC hDisC
  apply (h.comp F hF).congr
  intro j
  exact Filter.Eventually.of_forall fun p ↦ funext fun x ↦
    (physicalScreeningOnProduct_eq_regionalByScale m hm U (V j) q p
      (φ.regionalSample W ε (E j) p.1) (z j) (R j) (C j) (hCReach j)
      (fun y hy ↦ (regionalClampedScreeningInitial_eq_of_mem φ W hB strength ε counterterm
        (E j) Metric.isClosed_closedBall.measurableSet p.1
        (Metric.closedBall_subset_closedBall (hReach j) hy)).symm) x.1 x.2).symm

end FixedMass
