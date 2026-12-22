import PaperAlignment.FormSourceInput
import PaperAlignment.FormShortSpatial

/-! Replay of both the Hamiltonian and potential on the original
source. Equality at the readout level gives equality for all earlier
operators, hence also for the actual inverse and for both test types. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance inputMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (supply P) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {L B : ℝ} {E : Set (ℕ → Ω)}


theorem match_inputs {p : Course (Space Ω) m}
    (ho : p.Origin W φ L B) {u z : Space Ω} {j : ℕ}
    (h : m.data W φ p.i p.r j u = m.data W φ p.i p.r j z) :
    ∀ k ≤ j, (p.pre k).A u = (p.pre k).A z ∧ (p.pre k).V u = (p.pre k).V z := by
  obtain ⟨N,i,c,x,G,hG,hn,r,_,_,_,_,_,rfl⟩ := ho
  change m.data W φ i r j u = m.data W φ i r j z at h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  intro k hk
  let b := original W φ i B c d
  let P₀ := m.prior W r a hn b k
  let P₁ := m.startAt i r B c d a hn j k
  change P₀.A u = P₀.A z ∧ P₀.V u = P₀.V z
  have ha (w) : P₁.A (m.data W φ i r j w) = P₀.A w :=
    m.same_start W φ i r B c d a hn j k hk w
  have hv (w) : P₁.V (m.data W φ i r j w) = P₀.V w := by
    unfold P₀ P₁
    cases k with
    | zero => rfl
    | succ k => exact m.same_potential W φ i r B c d a hn j w k (Nat.le_of_succ_le hk) (fun _ => true)
  exact ⟨(ha u).symm.trans ((congrArg P₁.A h).trans (ha z)),
    (hv u).symm.trans ((congrArg P₁.V h).trans (hv z))⟩

structure SameObservation (v : Visit (supply P) scope) (u z : Space Ω) : Prop where
  prior : ∀ k ≤ v.j,
    (v.p.pre k).A u = (v.p.pre k).A z ∧ (v.p.pre k).V u = (v.p.pre k).V z
  window : v.site.window u = v.site.window z
  inverse : ∀ j, v.inverseAt j u = v.inverseAt j z
  potential : ∀ j, v.effAt j u = v.effAt j z
  observed : ∀ j {α : ℝ} (ha : 0 < α), v.observedAt j ha u = v.observedAt j ha z
  marked : ∀ j {α : ℝ} (ha : 0 < α) f, v.markedAt j ha f u = v.markedAt j ha f z

theorem same_observation (ho : v.p.Origin W φ L B) {u z : Space Ω}
    (h : m.data W φ v.p.i v.p.r v.j u = m.data W φ v.p.i v.p.r v.j z) :
    SameObservation v u z := by
  have hh := match_inputs ho h
  have hw : v.site.window u = v.site.window z := by
    simp only [Site.window,Visit.site,Course.site,(hh _ le_rfl).1]
  have hi (j) : v.inverseAt j u = v.inverseAt j z := by
    rw [Visit.inverseAt,Visit.inverseAt,(hh _ (Nat.sub_le _ j)).1]
  have hp (j) : v.effAt j u = v.effAt j z := by
    simp only [Visit.effAt,(hh _ (Nat.sub_le _ j)).2,hi]
  refine ⟨hh,hw,hi,hp,?_,?_⟩
  · intro j α ha
    simp only [Visit.observedAt,hw,hp]
  · intro j α ha f
    simp only [Visit.markedAt,hw,hi,(hh _ (Nat.sub_le _ j)).2]


open Source.Rows
variable {u z : Space Ω} {α : ℝ}

def applied (v : Visit (supply P) scope) (d : ℕ) (ha : 0 < α) (f : EuclideanRealL2)
    (u : Space Ω) : UnitTorusL2 :=
  let g := v.heatAt d ha ((v.site.window u).view.adjoint f)
  g - v.inverseAt d u ((v.p.pre (v.j-d)).V u g)

theorem SameObservation.applied_eq (h : SameObservation v u z)
    (d : ℕ) (ha : 0 < α) (f : EuclideanRealL2) :
    applied v d ha f u = applied v d ha f z := by
  simp only [applied,h.window,h.inverse,(h.prior _ (Nat.sub_le _ d)).2]

theorem SameObservation.peaks (h : SameObservation v u z)
    (d : ℕ) (ha : 0 < α) (i : Fin (grid v d).n) :
    peak v d ha i u = peak v d ha i z := by
  simp only [peak,Source.Rows.score,h.potential]

theorem SameObservation.rows (h : SameObservation v u z)
    (ha : 0 < α) (d M : ℕ) (i : Fin (slots d M)) :
    row v ha u d M i = row v ha z d M i := by
  unfold row
  split
  · exact h.peaks d ha _
  · rfl

theorem SameObservation.squares (h : SameObservation v u z)
    (ha : 0 < α) (d : ℕ) (M : ℝ) :
    Source.Rows.energy v ha d M u = Source.Rows.energy v ha d M z := by
  simp only [Source.Rows.energy,h.peaks]

theorem response_applied {b : ℕ → Visit (supply P) scope} {ω : ℕ → Space Ω}
    (x : Series b ω) (ha : 0 < α) (f : EuclideanRealL2) (j n : ℕ) :
    x.response ha f j n = applied (b n) j ha f (ω n) := by
  let y := x.track n
  unfold applied
  rw [y.heatAt j ha,(b n).inverseAt_eq j (y.stamp j) (y.medium j).step]
  rfl

end Critical.Shield.Alarm.OffBall
