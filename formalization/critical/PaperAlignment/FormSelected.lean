import PaperAlignment.FormQuiet
import Critical.AlarmTestingSeries

/-!
Comparison of weak limits, TeX T:formdom. R is the weak limit in the
selected series. At relative level d the heat time is the square of
the relative radius. Both comparison inverses are constructed in H¹.
-/
noncomputable section
namespace Critical.Shield.Alarm.Series
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h : EuclideanRealL2} {κ α : ℝ} {x : Series v z}

/-- The two comparison operators are uniquely characterized by their
variational equations. The last implication is operator equality, not
just equality of one diagonal element. -/
def WeakDom (x : Series v z) (sp : Sparse W v z) (h : EuclideanRealL2)
    (κ : ℝ) (d : ℕ) : Prop :=
  ∃ P K : RealOp,
    Form.IsInverse (x.depth_pos d) h P ∧ Form.IsInverse (x.depth_pos d) 0 K ∧
    (∀ Y, Form.IsInverse (x.depth_pos d) h Y → Y = P) ∧
    (∀ Y, Form.IsInverse (x.depth_pos d) 0 Y → Y = K) ∧
    (∀ f, 0 ≤ ⟪f,x.R d f⟫_ℝ ∧ ⟪f,x.R d f⟫_ℝ ≤ ⟪f,P f⟫_ℝ ∧
      ⟪f,P f⟫_ℝ ≤ κ⁻¹ * ⟪f,K f⟫_ℝ) ∧
    (sp.Quiet d → x.R d = P)

theorem formdom_of_moved
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (d : ℕ) (hm : ∀ f, x.Moved d f h) :
    x.WeakDom sp h κ d := by
  have ht := x.depth_limit hj d
  have hu : x.depth d ≤ 1 := le_of_tendsto ht (.of_forall fun n =>
    (div_le_one (windows v z n).pos).mpr ((x.track n).prior d))
  obtain ⟨⟨Y,hY⟩,⟨K,hK⟩⟩ := Form.inverses (x.depth_pos d) hu hk hk' hh
  have hsol (f : EuclideanRealL2) :=
    (hm f).solution talenti_sharp_sobolev_four hr sp hg (x.depth_pos d) ht
  refine ⟨Y,K,hY,hK,fun _ hb => Form.inverse_unique hk hk' hh hb hY,
    fun _ hb => Form.inverse_unique zero_lt_one le_rfl (by simp) hb hK,?_,?_⟩
  · intro f
    obtain ⟨T,hT,rfl⟩ := hY
    obtain ⟨D,hD,rfl⟩ := hK
    obtain ⟨sol⟩ := hsol f
    exact Form.order_of_profile hk hk' hh hT hD sol.profile
  · intro hquiet
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨sol⟩ := hsol f
    exact Form.unique hk hk' hh sol.four (Form.inverse_four hY f)
      ((hm f).quiet_eqn hr hg hquiet (x.depth_pos d) ht) (Form.inverse_eqn hY f)

/-- Use the selected weighted profile error and bounded active-cell
count. The weak equation, form domain and comparison operators are
all obtained inside the proof. -/
theorem formdom (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z)
    {ha : 0 < α} (ha' : α ≤ 1/4) (he : x.Envelope ha h)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (d : ℕ) : x.WeakDom sp h κ d :=
  formdom_of_moved hr hj hg sp hk hk' hh d (he.moved hr hj hg sp ha' d)

/-- Version directly from the countable tests on the selected
realizations. The comparison holds at every fixed relative level. -/
theorem formdom_of_weighted (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z)
    {a : RareWeightedProbeFamily} (ha : 0 < α) (ha' : α ≤ 1/4)
    {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted a (x.observed ha) G (fun j n => (v n).relative j))
    (hm : Matches a G (fun j => mul_pos ha (x.depth_pos j)) h)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (d : ℕ) : x.WeakDom sp h κ d :=
  formdom_of_moved hr hj hg sp hk hk' hh d (weighted_moved hr hj hg sp ha ha' hw hm d)

end Critical.Shield.Alarm.Series

#print axioms Critical.Shield.Alarm.Series.formdom
#print axioms Critical.Shield.Alarm.Series.formdom_of_weighted