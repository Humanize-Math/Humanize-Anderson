import Critical.AlarmTestingMarked
import Critical.ReadoutLine

/-! The two readings are defined on every sample, before any
subsequence or weak limit is chosen. Their equality to the quantities
on a selected trajectory follows by uniqueness of the inverse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


section Sample
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {s : Setup β} {m : Method s} {scope : Course Z m → Prop}

namespace Visit
variable (b : Visit μ scope) (j : ℕ)

def stamp := b.p.r.t (b.j-j+1)

theorem stamp_pos : 0 < b.stamp j := b.p.r.pos _

def inverseAt (ω : Z) :=
  Readout.resolved (Local.op b.p.a ((b.p.pre (b.j-j)).A ω) (b.stamp j))

def effAt (ω : Z) : UnitTorusOperator :=
  let U := (b.p.pre (b.j-j)).V ω;
  -U + U * b.inverseAt j ω * U

def heatAt {α : ℝ} (ha : 0 < α) :=
  terminalSmoothing α (b.stamp j) ha.le (b.stamp_pos j)

def observedAt {α : ℝ} (ha : 0 < α) (ω : Z) : RealOp :=
  let w := b.site.window ω
  let S := b.heatAt j ha
  w.view ∘L (w.t • ((S*b.effAt j ω*S).restrictScalars ℝ)) ∘L w.view.adjoint

def markedAt {α : ℝ} (ha : 0 < α) (f : EuclideanRealL2) (ω : Z) :=
  let u := b.heatAt j ha ((b.site.window ω).view.adjoint f)
  ‖u - b.inverseAt j ω ((b.p.pre (b.j-j)).V ω u)‖^2

theorem inverseAt_eq {ω : Z} {t : ℝ} (ht : t = b.stamp j)
    (a : Stage b.p.a ((b.p.pre (b.j-j)).A ω) t (10*s.δ)) :
    b.inverseAt j ω = a.R := by
  subst t
  have he : ∃ S, IsDomainInverse (Local.op b.p.a ((b.p.pre (b.j-j)).A ω) (b.stamp j)) S :=
    ⟨a.R,a.eqn⟩
  rw [inverseAt,Readout.resolved,dif_pos he,he.choose_spec.unique a.eqn]

theorem inverseAt_measurable (hr : Regular b.p) : Measurable (b.inverseAt j) := by
  refine (b.p.pre (b.j-j)).inverse_measurable (Screen.corr b.p.a (b.stamp j)) ?_
  intro ω
  have hk : b.j-j < b.p.r.k := (Nat.sub_le _ _).trans_lt b.inside
  obtain ⟨a⟩ := stage (b.p.pre (b.j-j)) ω (b.stamp_pos j)
    (mul_pos (by norm_num) s.pos)
    (hr.gap _ hk _ (b.p.r.step _ hk).1 le_rfl ω)
  rw [b.inverseAt_eq j rfl a]
  exact a.eqn

end Visit
end Sample

theorem Track.stamp {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (y : Track b ω) (j : ℕ) : (y.level j).s = b.stamp j := by
  cases j with
  | zero => rfl
  | succ i => exact y.time i

theorem Track.heatAt {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
    (y : Track b ω) (j : ℕ) {α : ℝ} (ha : 0 < α) :
    b.heatAt j ha = terminalSmoothing α (y.level j).s ha.le (y.level j).stage.pos := by
  unfold Visit.heatAt
  have he {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t = u) :
      terminalSmoothing α t ha.le ht = terminalSmoothing α u ha.le hu := by
    subst t
    rfl
  exact he _ _ (y.stamp j).symm

namespace Series
variable (x : Series v z) (j n : ℕ) {α : ℝ} (ha : 0 < α)

theorem observedAt :
    (v n).observedAt j ha (z n) = x.observed ha j n := by
  let y := x.track n
  unfold Visit.observedAt Visit.effAt
  rw [y.heatAt j ha,(v n).inverseAt_eq j (y.stamp j) (y.medium j).step]
  rfl

theorem markedAt (f : EuclideanRealL2) :
    (v n).markedAt (j+1) ha f (z n) = ‖x.perturbed ha.le f (j,n)‖^2 := by
  let y := x.track n
  unfold Visit.markedAt
  rw [y.heatAt (j+1) ha,(v n).inverseAt_eq (j+1) (y.stamp (j+1)) (y.medium (j+1)).step]
  rfl

end Series
end Critical.Shield.Alarm

