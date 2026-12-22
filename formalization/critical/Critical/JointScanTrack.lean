import Critical.JointOffTestedPath

/-! A physical scan extends through the entire mesh before the
current activation. It can start at the microscopic time or at the
mesoscopic cut, whose value agrees with the retained field. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

structure Track (v : Visit (law P : Measure (Space Ω)) scope) where
  k : ℕ
  prior : k ≤ v.j

def full (v : Visit (law P : Measure (Space Ω)) scope) : Track v := ⟨v.j,le_rfl⟩

namespace Track
variable (r : Track v) {j : ℕ} {x : ℝ}

def logRadius (_r : Track v) (j : ℕ) := Real.log (Real.sqrt (v.p.r.t j))

theorem time (j : ℕ) : radiusTime (r.logRadius j) = v.p.r.t j := by
  rw [radiusTime,logRadius,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _)),Real.sq_sqrt (v.p.r.pos _).le]

theorem interval (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    v.p.r.t j ≤ (Real.exp x)^2 ∧ (Real.exp x)^2 ≤ v.p.r.t (j+1) := by
  rw [← r.time j,← r.time (j+1)]
  exact ⟨pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.1) _,
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) _⟩

theorem ordered (j : ℕ) (hj : j ≤ r.k) :
    r.logRadius j ≤ r.logRadius (j+1) :=
  Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _))
    (Real.sqrt_le_sqrt (v.p.r.step j ((hj.trans r.prior).trans_lt v.inside)).1)

theorem incoming (hj : j < r.k) : r.logRadius (j+1) ∈ Icc (r.logRadius j) (r.logRadius (j+1)) :=
  ⟨r.ordered _ hj.le,le_rfl⟩

theorem outgoing (hj : j < r.k) : r.logRadius (j+1) ∈ Icc (r.logRadius (j+1)) (r.logRadius (j+1+1)) :=
  ⟨le_rfl,r.ordered _ hj⟩

def field (_r : Track v) (j : ℕ) (x : ℝ) (z : Space Ω) : UnitTorusOperator := by
  classical
  let d := v.p.pre j
  exact if h : Nonempty (Stage v.p.a (d.A z) (radiusTime x) (10*q.setup.δ)) then
      -d.V z + d.V z*(Classical.choice h).R*d.V z
    else 0

def velocity (j : ℕ) (x : ℝ) (z : Space Ω) :=
  r.field j x z * connector v.p.a x * r.field j x z

theorem field_eq (j : ℕ) (x : ℝ) (z : Space Ω)
    (a : Stage v.p.a ((v.p.pre j).A z) (radiusTime x) (10*q.setup.δ)) :
    let U := (v.p.pre j).V z
    r.field j x z = -U + U*a.R*U := by
  unfold field
  dsimp only
  rw [dif_pos (Nonempty.intro a),(Classical.choice (Nonempty.intro a)).eqn.unique a.eqn]

theorem exists_field (h : Regular v.p) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    Nonempty (Stage v.p.a ((v.p.pre j).A z) (radiusTime x) (10*q.setup.δ)) :=
  Alarm.stage (v.p.pre j) z (pos x) (mul_pos (by norm_num) q.setup.pos)
    (h.gap j ((hj.trans r.prior).trans_lt v.inside) _ (r.interval hx).1 (r.interval hx).2 z)

theorem cut (u : v.Retained) :
    r.field u.k (Real.log (Real.sqrt v.cut)) = u.effective := by
  funext z
  have ht : radiusTime (Real.log (Real.sqrt v.cut)) = v.cut := by
    rw [radiusTime,Real.exp_log (Real.sqrt_pos.mpr v.positive),Real.sq_sqrt v.positive.le]
  unfold field
  dsimp only
  rw [ht,dif_pos (Nonempty.intro (u.stage z)),
    (Classical.choice (Nonempty.intro (u.stage z))).eqn.unique (u.stage z).eqn]
  rfl

theorem experiment (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    ∃ p : Medium v.p.a (v.p.pre 0).ref (radiusTime x) (10*q.setup.δ),
      p.U = (v.p.pre j).V z ∧ p.effective = r.field j x z := by
  rw [← Visit.Retained.fixed_ref h j]
  let e := Classical.choice (r.exists_field h.regular hj hx z)
  exact ⟨⟨(v.p.pre j).V z,(v.p.pre j).symm z,e⟩,rfl,(r.field_eq j x z e).symm⟩

def medium (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :=
  (r.experiment h hj hx z).choose

theorem medium_eq (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    (r.medium h hj hx z).U = (v.p.pre j).V z ∧
    (r.medium h hj hx z).effective = r.field j x z :=
  (r.experiment h hj hx z).choose_spec

theorem field_symm (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) (u w : UnitTorusL2) :
    ⟪r.field j x z u,w⟫_ℂ = ⟪u,r.field j x z w⟫_ℂ := by
  rw [← (r.medium_eq h hj hx z).2]
  exact (r.medium h hj hx z).symm_eff u w

end Track

end Critical.Shield.Alarm.OffBall.Source.Scan
