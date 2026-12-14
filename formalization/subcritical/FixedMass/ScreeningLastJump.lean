import FixedMass.ScreeningRareSupport

/-! The last physical update on a single product of all randomness, with its
independent fresh draw separated from the prefix. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Collect the original noise and all previous configurations before the
fresh last configuration. -/
def screeningLastView (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) :
    (Ω × (Fin n → UnitTorusCandidate)) × UnitTorusCandidate :=
  ((p.1, p.2 ∘ Fin.castSucc), p.2 (Fin.last n))

theorem measurable_screeningLastView :
    Measurable (screeningLastView (Ω := Ω) (n := n)) :=
  (measurable_fst.prodMk (measurable_pi_lambda _ fun i ↦
    (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd)

/-- The complete schedule's law splits exactly into its prefix law and
the fresh last-radius Poisson draw. -/
theorem measurePreserving_screeningLastView (P : Measure Ω) [SFinite P] (L : ℝ)
    (q : Fin (n + 1) → ScreeningRadius) :
    MeasurePreserving screeningLastView (physicalScreeningProductLaw P L q)
      ((physicalScreeningProductLaw P L (q ∘ Fin.castSucc)).prod
        (poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L))) := by
  let ν (i : Fin (n + 1)) := poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw ((q i).poissonRate L)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitTorusCandidate) (Fin.last n)
  let M := Measure.pi (fun i : Fin n ↦ ν i.castSucc)
  let N := ν (Fin.last n)
  have he : MeasurePreserving e (Measure.pi ν) (N.prod M) := by
    simpa only [e, N, M, Fin.succAbove_last_apply] using
      (measurePreserving_piFinSuccAbove ν (Fin.last n))
  have hSplit : MeasurePreserving (Prod.swap ∘ e) (Measure.pi ν) (M.prod N) :=
    Measure.measurePreserving_swap.comp he
  have hLift : MeasurePreserving (Prod.map id (Prod.swap ∘ e))
      (P.prod (Measure.pi ν)) (P.prod (M.prod N)) := by
    refine ⟨measurable_id.prodMap hSplit.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hSplit.measurable, Measure.map_id, hSplit.map_eq]
  have h := ((measurePreserving_prodAssoc P M N).symm _).comp hLift
  convert h using 1
  funext p
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext i
      exact congrArg p.2 ((Fin.succAbove_last_apply i).symm)
  · rfl

private theorem physicalScreeningPath_concat (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω)) (s : ScreeningStep Ω) :
    physicalScreeningPath m hm U (ss.concat s) =
      (physicalScreeningPath m hm U ss).advance m hm s.radius s.candidates s.measurable_candidates := by
  induction ss generalizing U with
  | nil => rfl
  | cons a ss ih =>
    rw [List.concat_cons, physicalScreeningPath, physicalScreeningPath]
    exact ih _

theorem physicalScreeningOnProduct_succ (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius) :
    physicalScreeningOnProduct m hm U q =
      ((physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
        (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView)).advance
          m hm (q (Fin.last n)) (Prod.snd ∘ screeningLastView)
            (measurable_snd.comp measurable_screeningLastView) := by
  let V := Ω × (Fin (n + 1) → UnitTorusCandidate)
  let ss (i : Fin (n + 1)) : ScreeningStep V :=
    ⟨q i,fun p ↦ p.2 i,(measurable_pi_apply i).comp measurable_snd⟩
  let f : V → Ω × (Fin n → UnitTorusCandidate) := Prod.fst ∘ screeningLastView
  have hf : Measurable f := measurable_fst.comp measurable_screeningLastView
  have hPrefix :
      physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst)
        (List.ofFn (ss ∘ Fin.castSucc)) =
      (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex f hf := by
    unfold physicalScreeningOnProduct
    rw [← physicalScreeningPath_reindex, List.map_ofFn]
    rfl
  change physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst) (List.ofFn ss) = _
  rw [List.ofFn_succ', physicalScreeningPath_concat]
  change (physicalScreeningPath m hm (U.reindex Prod.fst measurable_fst)
    (List.ofFn (ss ∘ Fin.castSucc))).advance .. = _
  rw [hPrefix]
  rfl

/-- The actual increase of the screened operator at the last radius, as a
pointwise potential. -/
def physicalScreeningLastJump (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (q : Fin (n + 1) → ScreeningRadius) (p : Ω × (Fin (n + 1) → UnitTorusCandidate))
    (x : UnitTorus) : ℝ :=
  physicalScreeningIncrement m hm (q (Fin.last n))
    ((physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).reindex
      (Prod.fst ∘ screeningLastView) (measurable_fst.comp measurable_screeningLastView))
    (Prod.snd ∘ screeningLastView) (p,x)

theorem physicalScreeningOnProduct_value_eq_prefix_sub_lastJump (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (p : Ω × (Fin (n + 1) → UnitTorusCandidate)) (x : UnitTorus) :
    (physicalScreeningOnProduct m hm U q).value (p,x) =
      (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)).value ((screeningLastView p).1,x) -
        physicalScreeningLastJump m hm U q p x := by
  rw [physicalScreeningOnProduct_succ]
  rfl

/-- The §4 cell support bound on the actual joint law of the whole path. -/
theorem measure_physicalScreeningLastJump_support_cell_le (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n + 1) → ScreeningRadius)
    (L B : ℝ) (z : UnitTorus) (a : ℝ≥0∞)
    (hB : 16 ≤ B)
    (hWidth : (q (Fin.last n)).width = B * (q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) (hδ : 0 < (q (Fin.last n)).delta)
    (hRare : let Q := q (Fin.last n)
      ∀ x ∈ Metric.closedBall z (Q.radius + Q.centreReach),
        physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
          {ω | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
            ω x < 5 * Q.delta} ≤ a) :
    physicalScreeningProductLaw P L q
      {p | ∃ x ∈ Metric.closedBall z ((q (Fin.last n)).radius / 2),
        x ∈ tsupport (physicalScreeningLastJump m hm U q p)} ≤
      ENNReal.ofReal ((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * a +
      ENNReal.ofReal (Real.exp (-((B / 8) ^ 4 * L ^ 2))) := by
  let Q := q (Fin.last n)
  let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
  let E := screeningCellException m hm Q V z Q.radius
  have hReach : Q.radius ≤ Q.width / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    rw [mul_comm, hWidth]
    exact mul_le_mul_of_nonneg_right hB Q.radius_pos.le
  have hLaw := measurePreserving_screeningLastView P L q
  have hE := measurableSet_screeningCellException m hm Q V z Q.radius
  calc
    _ ≤ physicalScreeningProductLaw P L q (screeningLastView ⁻¹' E) := by
      apply measure_mono
      rintro p ⟨x,hx,hSupport⟩
      exact topologicalSupport_physicalScreeningIncrement_mem_cellException m hm Q V
        hδ z hReach (screeningLastView p) hx hSupport
    _ = _ := (Measure.map_apply hLaw.measurable hE).symm.trans (congrArg (fun μ ↦ μ E) hLaw.map_eq)
    _ ≤ _ := measure_screeningCellException_radius_le _ m hm Q V L B z a
      (by linarith) hWidth hSmall hRare

end FixedMass
