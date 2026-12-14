import FixedMass.PhysicalCandidateOnlyMecke
import FixedMass.PhysicalScreeningReordering

/-! The actual bounded and measurable insertion observable in the
Poisson derivative, including its response to reordering the candidates. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCandidateOnlyObservable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω J : Type*} [MeasurableSpace Ω]

def physicalCandidateOnlyInsertionObservable (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : (Ω × UnitTorus) × UnitTorusCandidate) : ℂ :=
  let θ := activationProbability q.delta (screeningEnergy m hm q U p.1.1 p.1.2)
  let H := physicalCandidateOnlyPhase m hm q U σ g s f
  (θ : ℂ)*(H (p.1.1,insertCandidate (p.1.2,-1) p.2)-H (p.1.1,p.2))

theorem measurable_physicalCandidateOnlyInsertionObservable (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) :
    Measurable (physicalCandidateOnlyInsertionObservable m hm q U σ g s f) := by
  let e (z : (Ω × UnitTorus) × UnitTorusCandidate) := ((z.1.2,(-1 : ℝ)),z.2)
  have he : Measurable e := ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have hInsert := (measurable_insertCandidate_joint ((0 : UnitTorus),0)).comp he
  have hTheta : Measurable (fun z : Ω × UnitTorus ↦
      activationProbability q.delta (screeningEnergy m hm q U z.1 z.2)) :=
    (activationProbability_continuous q.delta).measurable.comp (measurable_screeningEnergy m hm q U)
  have hH := measurable_physicalCandidateOnlyPhase m hm q U σ g s f
  exact (Complex.continuous_ofReal.measurable.comp (hTheta.comp measurable_fst)).mul
    ((hH.comp ((measurable_fst.comp measurable_fst).prodMk hInsert)).sub
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

theorem norm_physicalCandidateOnlyInsertionObservable_le_two (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) {σ g : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (p : (Ω × UnitTorus) × UnitTorusCandidate) :
    ‖physicalCandidateOnlyInsertionObservable m hm q U σ g s f p‖ ≤ 2 := by
  let H := physicalCandidateOnlyPhase m hm q U σ g s f
  have hH (z : Ω × UnitTorusCandidate) : ‖H z‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
      (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric z u v)
  let θ := activationProbability q.delta (screeningEnergy m hm q U p.1.1 p.1.2)
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := ⟨activationProfile_nonneg _,activationProfile_le_one _⟩
  change ‖(θ : ℂ)*(H (p.1.1,insertCandidate (p.1.2,-1) p.2)-H (p.1.1,p.2))‖ ≤ 2
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hθ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
    ((norm_sub_le _ _).trans ((add_le_add (hH _) (hH _)).trans_eq (by norm_num)))

theorem physicalCandidateOnlyInsertionObservable_eq_of_sameEntries
    {Ξ : Type*} [MeasurableSpace Ξ] (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2)
    (a : Ω) (b : Ξ) (x : UnitTorus) (w w' : UnitTorusCandidate) (hw : w.sameEntries w')
    (hU : ∀ y, U.value (a,y) = V.value (b,y)) :
    physicalCandidateOnlyInsertionObservable m hm q U σ g s f ((a,x),w) =
      physicalCandidateOnlyInsertionObservable m hm q V σ g s f ((b,x),w') := by
  have hOp : U.operator a = V.operator b := by
    ext f : 1
    apply Lp.ext
    filter_upwards [U.operator_coe a f,V.operator_coe b f] with y hy hy'
    rw [hy,hy',hU y]
  have hEnergy : screeningEnergy m hm q U a x = screeningEnergy m hm q V b x := by
    unfold screeningEnergy
    rw [hOp]
  have hIns : (insertCandidate (x,(-1 : ℝ)) w).sameEntries (insertCandidate (x,(-1 : ℝ)) w') := by
    intro p
    rw [exists_insertCandidate_entry_iff,exists_insertCandidate_entry_iff,hw p]
  have hOp₀ := physicalCandidateOnlyScreening_operator_eq_of_sameEntries m hm q U V a b w w' hw hU
  have hOp₁ := physicalCandidateOnlyScreening_operator_eq_of_sameEntries m hm q U V a b _ _ hIns hU
  simp only [physicalCandidateOnlyInsertionObservable,physicalCandidateOnlyPhase,hEnergy,hOp₀,hOp₁]

end
end FixedMass
