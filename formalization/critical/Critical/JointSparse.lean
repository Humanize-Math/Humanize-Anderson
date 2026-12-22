import Critical.JointCrude
import Critical.AlarmPrefix
import Critical.JointYoung

/-! At a prescribed spatial point it suffices to pay for the alarm
at the label of that point. No count of all cells appears. A bad set
for the response can depend on the evaluation point. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

private theorem split_square {X : Z → ℝ} (hm : Measurable X)
    {L D p ε : ℝ} (hp : μ.real {z | X z ≠ 0} ≤ p)
    (hh : μ.real {z | L < |X z|} ≤ ε) (hc : ∀ z, |X z| ≤ D) :
    (∫ z, X z^2 ∂μ) ≤ p*L^2+ε*D^2 := by
  let A := {z | X z ≠ 0}
  let E := {z | L < |X z|}
  have ha : MeasurableSet A := (measurableSet_eq_fun hm measurable_const).compl
  have he : MeasurableSet E := measurableSet_lt measurable_const hm.abs
  have hi := (integrable_const (μ := μ) (L^2)).indicator ha
  have hj := (integrable_const (μ := μ) (D^2)).indicator he
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.add hj)
    (.of_forall fun z => ?_)).trans ?_
  · rw [Pi.add_apply]
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (sq_le_sq.mpr ((hc z).trans (le_abs_self D))).trans
        (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _))
    rw [Set.indicator_of_not_mem hz,add_zero]
    by_cases hz' : z ∈ A
    · rw [Set.indicator_of_mem hz']
      exact sq_le_sq.mpr ((le_of_not_gt hz).trans (le_abs_self L))
    rw [Set.indicator_of_not_mem hz']
    have h₀ : X z = 0 := not_ne_iff.mp hz'
    simp [h₀]
  · rw [integral_add' hi hj,integral_indicator_const _ ha,integral_indicator_const _ he,
      smul_eq_mul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

theorem sparse_energy {a b : Z → C(UnitTorus,ℝ)} (ha : Measurable a) (hb : Measurable b)
    {L D p ε : ℝ} (pa : ∀ x, μ.real {z | a z x ≠ 0} ≤ p)
    (pb : ∀ x, μ.real {z | b z x ≠ 0} ≤ p)
    (hh : ∀ x, μ.real {z | L < |a z x-b z x|} ≤ ε)
    (hc : ∀ z x, |a z x-b z x| ≤ D) :
    Integrable (fun z => maskEnergy (a z) (b z)) μ ∧
      (∫ z, maskEnergy (a z) (b z) ∂μ) ≤ (p+p)*L^2+ε*D^2 := by
  let X (z : Z × UnitTorus) := a z.1 z.2 - b z.1 z.2
  have hm : Measurable X := by
    have he (f : Z → C(UnitTorus,ℝ)) (hf : Measurable f) :
        Measurable (fun z : Z × UnitTorus => f z.1 z.2) :=
      continuous_eval.measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd)
    exact (he a ha).sub (he b hb)
  have hi : Integrable (fun z => X z^2) (μ.prod volume) := by
    refine (integrable_const (D^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hc _ _).trans (le_abs_self D))
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ z, ∫ x : UnitTorus, X (z,x)^2 ∂volume ∂μ) ≤ _
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right
    (integrable_const ((p+p)*L^2+ε*D^2)) (fun x => ?_)).trans_eq (by simp)
  apply split_square (hm.comp measurable_prodMk_right) _ (hh x) (fun z => hc z x)
  have hsub : {z | a z x-b z x ≠ 0} ⊆ {z | a z x ≠ 0} ∪ {z | b z x ≠ 0} := by
    intro z hz
    change a z x ≠ 0 ∨ b z x ≠ 0
    by_contra! h
    exact hz (sub_eq_zero.mpr (h.1.trans h.2.symm))
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (pa x) (pb x)))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β L B N c x : ℝ} {q : Plan β}
  {m : Method q.setup} {i : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)}

theorem point_alarm (h : Alarm.Numbers W φ m L B N i c x hG)
    (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
    (j : ℕ) (hj : j < r.k) (y : UnitTorus) :
    (supply P).real {z | m.decisionAt W φ i r B (matrixKinetic G hG)
      (matrixHeat G hG) hn c j z y ≠ 0} ≤ deviation i x (micro L B i) (r.t (j+1)) := by
  let a := matrixHeat G hG
  let b := original W φ i B c (matrixKinetic G hG)
  let u := (r.tiles j).label y
  refine (measureReal_mono ?_).trans
    ((measureReal_mono (m.alarms W r a hn b j u)).trans (h hn r j hj u))
  intro z hz
  exact ⟨y,rfl,hz⟩

end Critical.Shield.Method
