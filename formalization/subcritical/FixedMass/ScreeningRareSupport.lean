import FixedMass.ScreeningLocality
import FixedMass.ScreeningPhysicalProperties

/-! The cell support estimate from the one-centre Rayleigh rarity and the actual
fresh marked Poisson draw. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

section JointHits

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem measurable_candidate_length :
    Measurable (fun w : CandidateConfiguration X => w.1) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun _ : Fin n → X ↦ n) ⁻¹' S)
  exact (measurable_const (a := n)) hS

def candidateAt (x₀ : X) (i : ℕ) (w : CandidateConfiguration X) : X :=
  if h : i < w.1 then w.2 ⟨i,h⟩ else x₀

theorem measurable_candidateAt (x₀ : X) (i : ℕ) : Measurable (candidateAt x₀ i) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((candidateAt x₀ i ∘ candidateMk n) ⁻¹' S)
  by_cases hn : i < n
  · have h : Measurable (fun u : Fin n → X ↦ u ⟨i,hn⟩) := measurable_pi_apply _
    rw [show candidateAt x₀ i ∘ candidateMk n = (fun u : Fin n → X ↦ u ⟨i,hn⟩) by
      funext u
      simp [candidateAt, candidateMk, hn]]
    exact h hS
  · have h : Measurable (fun _ : Fin n → X ↦ x₀) := measurable_const
    rw [show candidateAt x₀ i ∘ candidateMk n = (fun _ : Fin n → X ↦ x₀) by
      funext u
      simp [candidateAt, candidateMk, hn]]
    exact h hS

/-- Candidate hits in a jointly measurable random region. -/
def jointCandidateHits (H : Set (Ω × X)) : Set (Ω × CandidateConfiguration X) :=
  {p | ∃ j : Fin p.2.1, (p.1,p.2.2 j) ∈ H}

theorem measurableSet_jointCandidateHits (x₀ : X) {H : Set (Ω × X)} (hH : MeasurableSet H) :
    MeasurableSet (jointCandidateHits H) := by
  have hEq : jointCandidateHits H = ⋃ i : ℕ,
      {p : Ω × CandidateConfiguration X | i < p.2.1} ∩
      (fun p : Ω × CandidateConfiguration X ↦ (p.1,candidateAt x₀ i p.2)) ⁻¹' H := by
    ext p
    simp only [jointCandidateHits, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,j.isLt,by simpa only [candidateAt, dif_pos j.isLt, Fin.eta] using hj⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,hi⟩,by simpa only [candidateAt, dif_pos hi] using h⟩
  rw [hEq]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_lt measurable_const (measurable_candidate_length.comp measurable_snd)).inter
    (hH.preimage (measurable_fst.prodMk ((measurable_candidateAt x₀ i).comp measurable_snd)))

/-- The intensity estimate also holds for a region depending on the independent
prefix of the experiment. -/
theorem poissonCandidates_joint_hits_le (x₀ : X) (P : Measure Ω)
    (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ≥0)
    {H : Set (Ω × X)} (hH : MeasurableSet H) :
    P.prod (poissonCandidates μ r) (jointCandidateHits H) ≤ (r : ℝ≥0∞) * P.prod μ H := by
  rw [Measure.prod_apply (measurableSet_jointCandidateHits x₀ hH), Measure.prod_apply hH,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hH)]
  exact lintegral_mono fun ω ↦ poissonCandidates_hits_le μ r
    (hH.preimage (measurable_const.prodMk measurable_id))

end JointHits

section Physical

variable {Ω : Type*} [MeasurableSpace Ω]

private def rareCentreRegion (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) (R : ℝ) :
    Set (Ω × (UnitTorus × ℝ)) :=
  {p | p.2.1 ∈ Metric.closedBall z R ∧ screeningEnergy m hm q U p.1 p.2.1 < 5 * q.delta}

private theorem measurableSet_rareCentreRegion (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) (R : ℝ) :
    MeasurableSet (rareCentreRegion m hm q U z R) :=
  (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd.fst).inter
    (measurableSet_lt ((measurable_screeningEnergy m hm q U).comp
      (measurable_fst.prodMk measurable_snd.fst)) measurable_const)

private theorem measure_markedCentreRegion (E : Set UnitTorus) :
    unitTorusMarkedCentreLaw (E ×ˢ (univ : Set ℝ)) = (volume : Measure UnitTorus) E := by
  rw [unitTorusMarkedCentreLaw, Measure.prod_prod, measure_univ, mul_one]

private theorem markedCentre_zeroMark :
    unitTorusMarkedCentreLaw ((univ : Set UnitTorus) ×ˢ Iic (0 : ℝ)) = 0 := by
  rw [unitTorusMarkedCentreLaw, Measure.prod_prod, ActivationDecisionTree.uniformMark,
    Measure.restrict_apply' measurableSet_Icc]
  have h : Iic (0 : ℝ) ∩ Icc 0 1 ⊆ {(0 : ℝ)} := by
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1 hx.2.1)
  rw [measure_mono_null h (measure_singleton _), mul_zero]

private theorem measure_rareCentreRegion_le (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (z : UnitTorus) (R : ℝ) (a : ℝ≥0∞)
    (hRare : ∀ x ∈ Metric.closedBall z R,
      P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ a) :
    P.prod unitTorusMarkedCentreLaw (rareCentreRegion m hm q U z R) ≤
      a * (volume : Measure UnitTorus) (Metric.closedBall z R) := by
  rw [Measure.prod_apply_symm (measurableSet_rareCentreRegion m hm q U z R)]
  let E : Set (UnitTorus × ℝ) := Metric.closedBall z R ×ˢ (univ : Set ℝ)
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  calc
    _ ≤ ∫⁻ y, E.indicator (fun _ ↦ a) y ∂unitTorusMarkedCentreLaw := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy]
        exact hRare y.1 hy.1 |>.trans' (measure_mono (fun _ h ↦ h.2))
      · rw [indicator_of_not_mem hy]
        change P ((fun ω : Ω ↦ (ω,y)) ⁻¹' rareCentreRegion m hm q U z R) ≤ 0
        have hEmpty : (fun ω : Ω ↦ (ω,y)) ⁻¹' rareCentreRegion m hm q U z R = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro ω hω
          exact hy ⟨hω.1,mem_univ _⟩
        rw [hEmpty, measure_empty]
    _ = _ := by
      rw [lintegral_indicator_const hE, show unitTorusMarkedCentreLaw E = volume
        (Metric.closedBall z R) from measure_markedCentreRegion _]

/-- A measurable envelope for cells intersecting one physical screening increment. -/
def screeningCellException (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) (R : ℝ) :
    Set (Ω × UnitTorusCandidate) :=
  jointCandidateHits (rareCentreRegion m hm q U z (R + q.centreReach)) ∪
    (univ ×ˢ {w | ∃ j : Fin w.1, w.2 j ∈
      Metric.closedBall z (R + q.centreReach) ×ˢ Iic (0 : ℝ)}) ∪
    (univ ×ˢ avoids (Metric.closedBall z (q.width / 16) ×ˢ (univ : Set ℝ)))

theorem measurableSet_screeningCellException (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) (R : ℝ) :
    MeasurableSet (screeningCellException m hm q U z R) := by
  have hZero : {w : UnitTorusCandidate | ∃ j : Fin w.1, w.2 j ∈
      Metric.closedBall z (R + q.centreReach) ×ˢ Iic (0 : ℝ)} =
      (avoids (Metric.closedBall z (R + q.centreReach) ×ˢ Iic (0 : ℝ)))ᶜ := by
    ext w
    simp [avoids, not_forall]
  unfold screeningCellException
  rw [hZero]
  exact ((measurableSet_jointCandidateHits (0,0) (measurableSet_rareCentreRegion m hm q U z _)).union
    (MeasurableSet.univ.prod (measurableSet_avoids
      (Metric.isClosed_closedBall.measurableSet.prod measurableSet_Iic)).compl)).union
    (MeasurableSet.univ.prod (measurableSet_avoids
      (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)))

private theorem restrict_exists_of_imp {X : Type*} (A : Set X)
    (w : CandidateConfiguration X) (p : X → Prop) (h : ∀ x, p x → x ∈ A) :
    (∃ i, p ((restrictCandidates A w).2 i)) ↔ ∃ i, p (w.2 i) :=
  (exists_restrictCandidates_iff A w p).trans
    (exists_congr fun i ↦ and_iff_right_of_imp (h (w.2 i)))

/-- The cell exception is determined by the regional pre-update potential
and only the final marks in the ball of candidate reach. -/
theorem screeningCellException_iff_of_agree {Ξ : Type*} [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (ω : Ω) (η : Ξ) (w : UnitTorusCandidate) (z : UnitTorus) (R : ℝ)
    (C : Set UnitTorus)
    (hC : Metric.closedBall z (R + q.centreReach) ⊆ C)
    (hCover : Metric.closedBall z (q.width / 16) ⊆ C)
    (hU : ∀ y ∈ Metric.closedBall z (R + q.inputReach), U.value (ω,y) = V.value (η,y)) :
    (ω,w) ∈ screeningCellException m hm q U z R ↔
      (η,restrictCandidates (C ×ˢ univ) w) ∈ screeningCellException m hm q V z R := by
  have hEnergy (y) (hy : y ∈ Metric.closedBall z (R + q.centreReach)) :
      screeningEnergy m hm q U ω y = screeningEnergy m hm q V η y := by
    apply screeningEnergy_eq_of_agree m hm q U V ω η y
    intro x hx
    apply hU
    rw [Metric.mem_closedBall] at hx hy ⊢
    have hWidth : q.centreReach + q.width / 2 ≤ q.inputReach := by
      unfold ScreeningRadius.centreReach ScreeningRadius.inputReach
      linarith [le_max_right 0 q.width]
    linarith [dist_triangle x y z]
  unfold screeningCellException
  simp only [mem_union, mem_prod, mem_univ, true_and]
  apply or_congr (or_congr ?_ ?_) ?_
  · change (∃ j : Fin w.1, (w.2 j).1 ∈ Metric.closedBall z (R + q.centreReach) ∧
        screeningEnergy m hm q U ω (w.2 j).1 < 5 * q.delta) ↔ _
    have hImp (p : UnitTorus × ℝ) (hp : p.1 ∈ Metric.closedBall z (R + q.centreReach) ∧
        screeningEnergy m hm q V η p.1 < 5 * q.delta) : p ∈ C ×ˢ (univ : Set ℝ) :=
      ⟨hC hp.1,mem_univ _⟩
    rw [show (η,restrictCandidates (C ×ˢ univ) w) ∈
        jointCandidateHits (rareCentreRegion m hm q V z (R + q.centreReach)) ↔
        ∃ j : Fin w.1, (w.2 j).1 ∈ Metric.closedBall z (R + q.centreReach) ∧
          screeningEnergy m hm q V η (w.2 j).1 < 5 * q.delta from
      restrict_exists_of_imp _ w _ hImp]
    apply exists_congr
    intro j
    exact and_congr_right (fun hj ↦ by rw [hEnergy _ hj])
  · exact (restrict_exists_of_imp (C ×ˢ (univ : Set ℝ)) w
      (fun p ↦ p ∈ Metric.closedBall z (R + q.centreReach) ×ˢ Iic (0 : ℝ))
      (fun p hp ↦ ⟨hC hp.1,mem_univ p.2⟩)).symm
  · have h := restrict_exists_of_imp (C ×ˢ (univ : Set ℝ)) w
      (fun p ↦ p ∈ Metric.closedBall z (q.width / 16) ×ˢ (univ : Set ℝ))
      (fun p hp ↦ ⟨hCover hp.1,mem_univ p.2⟩)
    simpa only [avoids, mem_setOf_eq, not_exists, not_not] using h.not.symm

private theorem screeningEnergy_reindex_fst (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω × UnitTorusCandidate) (x : UnitTorus) :
    screeningEnergy m hm q (U.reindex Prod.fst measurable_fst) p x =
      screeningEnergy m hm q U p.1 x :=
  screeningEnergy_eq_of_agree m hm q _ _ _ _ x (fun _ _ ↦ rfl)

/-- On a cell of radius at most one sixteenth of the tested width, every
nonzero increment implies a rare centre, a null zero mark, or a Poisson void. -/
theorem nonzero_physicalScreeningIncrement_mem_cellException
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (hδ : 0 < q.delta) (z : UnitTorus) {R : ℝ} (hR : R ≤ q.width / 16)
    (p : Ω × UnitTorusCandidate) {x : UnitTorus} (hx : x ∈ Metric.closedBall z R)
    (hNonzero : physicalScreeningIncrement m hm q (U.reindex Prod.fst measurable_fst)
      Prod.snd (p,x) ≠ 0) : p ∈ screeningCellException m hm q U z R := by
  classical
  have hRegion : x ∈ screeningRegion q.width q.delta (fun j ↦ (p.2.2 j).1)
      (fun j ↦ (p.2.2 j).2) (screeningEnergy m hm q U p.1) := by
    unfold physicalScreeningIncrement addScreeningPotential at hNonzero
    simp only [screeningEnergy_reindex_fst] at hNonzero
    exact Classical.byContradiction fun h ↦ hNonzero (if_neg h)
  rcases hRegion with ⟨j,hMark,hNear⟩ | hVoid
  · have hCentre : (p.2.2 j).1 ∈ Metric.closedBall z (R + q.centreReach) := by
      rw [Metric.mem_closedBall] at hx ⊢
      have hStep : dist x (p.2.2 j).1 ≤ q.centreReach :=
        hNear.trans (mul_le_mul_of_nonneg_left (le_max_right 0 q.width) (by norm_num))
      rw [dist_comm] at hStep
      linarith [dist_triangle (p.2.2 j).1 x z]
    by_cases hRare : screeningEnergy m hm q U p.1 (p.2.2 j).1 < 5 * q.delta
    · exact Or.inl (Or.inl ⟨j,hCentre,hRare⟩)
    · rw [activationProbability_eq_zero hδ (le_of_not_gt hRare)] at hMark
      exact Or.inl (Or.inr ⟨mem_univ _,j,hCentre,hMark⟩)
  · apply Or.inr
    refine ⟨mem_univ _,fun j hj ↦ ?_⟩
    have hDist := Metric.mem_closedBall.mp hj.1
    have hx' := Metric.mem_closedBall.mp hx
    have hTri := dist_triangle x z (p.2.2 j).1
    rw [dist_comm z] at hTri
    linarith [hVoid j]

/-- Probability of the actual cell exception. The first term is the Poisson
intensity times the one-centre rare-event bound and the second is exact void
probability for a covering ball. -/
theorem measure_screeningCellException_le (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (L : ℝ) (z : UnitTorus) (R : ℝ) (a : ℝ≥0∞)
    (hRare : ∀ x ∈ Metric.closedBall z (R + q.centreReach),
      P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ a) :
    P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
        (screeningCellException m hm q U z R) ≤
      (q.poissonRate L : ℝ≥0∞) * (a * (volume : Measure UnitTorus)
        (Metric.closedBall z (R + q.centreReach))) +
      ENNReal.ofReal (Real.exp (-((q.poissonRate L : ℝ≥0) * (volume : Measure UnitTorus).real
        (Metric.closedBall z (q.width / 16))))) := by
  let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
  have hHit := (poissonCandidates_joint_hits_le (0,0) P unitTorusMarkedCentreLaw (q.poissonRate L)
    (measurableSet_rareCentreRegion m hm q U z (R + q.centreReach))).trans
      (mul_le_mul_left' (measure_rareCentreRegion_le P m hm q U z _ a hRare) _)
  have hZero : ν {w | ∃ j : Fin w.1, w.2 j ∈
      Metric.closedBall z (R + q.centreReach) ×ˢ Iic (0 : ℝ)} = 0 := by
    apply le_antisymm _ bot_le
    have h := poissonCandidates_hits_le unitTorusMarkedCentreLaw (q.poissonRate L)
      (MeasurableSet.univ.prod (measurableSet_Iic (a := (0 : ℝ))))
    rw [markedCentre_zeroMark, mul_zero] at h
    refine (measure_mono (μ := ν) (t := {w | ∃ j : Fin w.1, w.2 j ∈
      (univ : Set UnitTorus) ×ˢ Iic (0 : ℝ)}) ?_).trans h
    rintro w ⟨j,hj⟩
    exact ⟨j,mem_univ _,hj.2⟩
  have hVoid := poissonCandidates_avoids unitTorusMarkedCentreLaw (q.poissonRate L)
    (B := Metric.closedBall z (q.width / 16) ×ˢ (univ : Set ℝ))
    (Metric.isClosed_closedBall.measurableSet.prod (MeasurableSet.univ (α := ℝ)))
  rw [Measure.real_def, measure_markedCentreRegion, ← Measure.real_def] at hVoid
  unfold screeningCellException
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans ?_) ?_)
  · rw [Measure.prod_prod, hZero, mul_zero, add_zero]
    exact hHit
  · rw [Measure.prod_prod, measure_univ, one_mul]
    exact hVoid.le

/-- Haar volume of a cube for the intrinsic sup metric on the unit torus. -/
theorem unitTorus_volume_closedBall (z : UnitTorus) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure UnitTorus) (Metric.closedBall z R) =
      ENNReal.ofReal ((min 1 (2 * R)) ^ 4) := by
  have hMin : 0 ≤ min 1 (2 * R) := le_min zero_le_one (by positivity)
  rw [volume_pi_closedBall z hR]
  simp_rw [AddCircle.volume_closedBall]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hMin]

theorem unitTorus_volume_closedBall_le (z : UnitTorus) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure UnitTorus) (Metric.closedBall z R) ≤ ENNReal.ofReal ((2 * R) ^ 4) := by
  rw [unitTorus_volume_closedBall z hR]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min zero_le_one (by positivity))
    (min_le_right _ _) _)

/-- One cube of physical side length `q.radius` meets the topological support
of the screening jump only on the indicated measurable cell exception. -/
theorem topologicalSupport_physicalScreeningIncrement_mem_cellException
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (hδ : 0 < q.delta) (z : UnitTorus) (hWidth : q.radius ≤ q.width / 16)
    (p : Ω × UnitTorusCandidate) {x : UnitTorus} (hx : x ∈ Metric.closedBall z (q.radius / 2))
    (hSupport : x ∈ tsupport (fun y ↦ physicalScreeningIncrement m hm q
      (U.reindex Prod.fst measurable_fst) Prod.snd (p,y))) :
    p ∈ screeningCellException m hm q U z q.radius := by
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hSupport (q.radius / 2)
    (div_pos q.radius_pos (by norm_num))
  apply nonzero_physicalScreeningIncrement_mem_cellException m hm q U hδ z hWidth p _ hy
  rw [Metric.mem_closedBall] at hx ⊢
  have h := dist_triangle y x z
  rw [dist_comm y x] at h
  linarith

/-- At tori larger than the covering ball, this is the cell probability
`C(B) L² a + exp (-c(B) L²)` with explicit constants. For the manuscript
one-centre estimate take `a = ofReal (exp (-I(t) * L))`. -/
theorem measure_screeningCellException_radius_le (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (L B : ℝ) (z : UnitTorus) (a : ℝ≥0∞)
    (hB : 0 ≤ B) (hWidth : q.width = B * q.radius) (hSmall : q.width ≤ 8)
    (hRare : ∀ x ∈ Metric.closedBall z (q.radius + q.centreReach),
      P {ω | screeningEnergy m hm q U ω x < 5 * q.delta} ≤ a) :
    P.prod (poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L))
        (screeningCellException m hm q U z q.radius) ≤
      ENNReal.ofReal ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * a +
      ENNReal.ofReal (Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  have hWidth₀ : 0 ≤ q.width := hWidth ▸ mul_nonneg hB q.radius_pos.le
  have hRadius₀ : 0 ≤ q.radius + q.centreReach :=
    add_nonneg q.radius_pos.le q.centreReach_nonneg
  have hRadius : q.radius + q.centreReach = (1 + 2 * B) * q.radius := by
    rw [ScreeningRadius.centreReach, max_eq_right hWidth₀, hWidth]
    ring
  have hRate : ((q.poissonRate L : ℝ≥0) : ℝ) = L ^ 2 * q.radius⁻¹ ^ 4 := rfl
  have hRareTerm : (q.poissonRate L : ℝ≥0∞) * ENNReal.ofReal ((2 *
      (q.radius + q.centreReach)) ^ 4) = ENNReal.ofReal ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (q.poissonRate L).coe_nonneg,
      hRate, hRadius]
    congr 1
    field_simp [q.radius_pos.ne']
    ring
  have hVoidTerm : ((q.poissonRate L : ℝ≥0) : ℝ) * (volume : Measure UnitTorus).real
      (Metric.closedBall z (q.width / 16)) = (B / 8) ^ 4 * L ^ 2 := by
    have hBall : 0 ≤ q.width / 16 := by positivity
    have hSmall' : 2 * (q.width / 16) ≤ 1 := by linarith
    rw [Measure.real_def, unitTorus_volume_closedBall z hBall, min_eq_right hSmall',
      ENNReal.toReal_ofReal (by positivity), hRate, hWidth]
    field_simp [q.radius_pos.ne']
    ring
  refine (measure_screeningCellException_le P m hm q U L z q.radius a hRare).trans ?_
  rw [hVoidTerm]
  apply add_le_add_right
  calc
    _ = ((q.poissonRate L : ℝ≥0∞) * (volume : Measure UnitTorus)
        (Metric.closedBall z (q.radius + q.centreReach))) * a := by ac_rfl
    _ ≤ ((q.poissonRate L : ℝ≥0∞) * ENNReal.ofReal ((2 *
        (q.radius + q.centreReach)) ^ 4)) * a :=
      mul_le_mul_right' (mul_le_mul_left' (unitTorus_volume_closedBall_le z hRadius₀) _) a
    _ = _ := by rw [hRareTerm]

end Physical

end FixedMass
