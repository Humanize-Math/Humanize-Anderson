import Critical.AlarmMassDynamics
import Critical.AlarmMassChange
import Critical.AlarmMassConnector
import Critical.AlarmMassGaussian
import Critical.StayGreen

/-! Each insertion is evaluated between the distorted constant
vectors, one before and one after the mask. Only the potential
increment appears between them. The generator is fixed throughout. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Modes Readout Seed Set Mass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 930000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : v.Retained) (h : v.p.Origin W φ L B)

include h in
theorem fixed_ref (j : ℕ) : (v.p.pre j).ref = (v.p.pre 0).ref := by
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,h⟩ := h
  rw [h]
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let f := m.rule W r (matrixHeat G hG) ⌊i.length⌋₊
  exact (f.principal r hn d j).trans (f.principal r hn d 0).symm

variable {j : ℕ} (hj : j ≤ r.k) {x : ℝ}
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))

include h hj hx in
theorem experiment (z : Space Ω) : ∃ p : Medium v.p.a (v.p.pre 0).ref
    (radiusTime x) (10*q.setup.δ),
    p.U = (v.p.pre j).V z ∧ p.effective = r.field j x z := by
  rw [← fixed_ref h j]
  let e := Classical.choice (r.exists_field h.regular hj hx z)
  refine ⟨⟨(v.p.pre j).V z,(v.p.pre j).symm z,e⟩,rfl,?_⟩
  have he := r.field_eq j x z
  rw [min_eq_left hj] at he
  exact (he e).symm

def medium (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k) {x : ℝ}
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :=
  (r.experiment h hj hx z).choose

include h hj hx in
theorem medium_eq (z : Space Ω) :
    (r.medium h hj hx z).U = (v.p.pre j).V z ∧
    (r.medium h hj hx z).effective = r.field j x z :=
  (r.experiment h hj hx z).choose_spec

include h hj hx in
theorem field_symm (z : Space Ω) (u w : UnitTorusL2) :
    ⟪r.field j x z u,w⟫_ℂ = ⟪u,r.field j x z w⟫_ℂ := by
  rw [← (r.medium_eq h hj hx z).2]
  exact (r.medium h hj hx z).symm_eff u w

include h hj hx in
theorem mode_moments :
    ∃ (d : Moment (r.logRadius j) (r.logRadius (j+1)) (r.X j))
      (e : Moment (r.logRadius j) (r.logRadius (j+1)) (r.Y j)),
      (∀ z, |r.X j x z| ≤ d.bound) ∧ (∀ z, |r.Y j x z| ≤ e.bound) := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by
    rw [ha,hk,matrixKinetic_eq_heat]
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  let d := r.xMoment h.regular hj hd hc hu
  let e := r.yMoment h.regular hj hd hc hu
  exact ⟨d,e,d.size x hx,e.size x hx⟩

include h hj hx in
theorem x_square : MemLp (r.X j x) 2 (law P : Measure (Space Ω)) := by
  obtain ⟨d,_,_⟩ := r.mode_moments h hj hx
  exact d.memLp hx

variable (hi : j < r.k)

include hi in
theorem incoming : r.logRadius (j+1) ∈ Icc (r.logRadius j) (r.logRadius (j+1)) :=
  ⟨r.ordered _ hi.le, le_rfl⟩

include hi in
theorem outgoing : r.logRadius (j+1) ∈ Icc (r.logRadius (j+1)) (r.logRadius (j+1+1)) :=
  ⟨le_rfl, r.ordered _ hi⟩

def inserted (h : v.p.Origin W φ L B) {j : ℕ} (hi : j < r.k) (z : Space Ω) : ℝ :=
  let p := r.medium h hi (r.outgoing hi) z
  let b := r.medium h hi.le (r.incoming hi) z
  (-((⟪((v.p.pre (j+1)).V z-(v.p.pre j).V z) (p.state unitVector),b.state unitVector⟫_ℂ).re))

include h hi in
theorem inserted_eq (z : Space Ω) :
    r.X (j+1) (r.logRadius (j+1)) z - r.X j (r.logRadius (j+1)) z = r.inserted h hi z := by
  have he := (r.medium h hi (r.outgoing hi) z).difference
    (r.medium h hi.le (r.incoming hi) z) (Stay.wave 0) unitVector
  obtain ⟨ha,hb⟩ := r.medium_eq h hi (r.outgoing hi) z
  obtain ⟨hc,hd⟩ := r.medium_eq h hi.le (r.incoming hi) z
  rw [ha,hb,hc,hd] at he
  exact congrArg Complex.re he

include h hi in
theorem insertion {H : ℝ}
    (hh : Change (law P : Measure (Space Ω)) (r.X j (r.logRadius (j+1)))
      (r.inserted h hi) H) :
    |r.profile (j+1) (r.logRadius (j+1)) - r.profile j (r.logRadius (j+1))| ≤ H :=
  hh.bound (r.x_square h hi (r.outgoing hi)) (r.x_square h hi.le (r.incoming hi))
    (.of_forall (r.inserted_eq h hi))

end Critical.Shield.Alarm.Visit.Retained
