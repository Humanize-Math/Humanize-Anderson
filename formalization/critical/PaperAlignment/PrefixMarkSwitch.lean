import PaperAlignment.PrefixMarkJump

/-! The marked mean changes by o(1) across any completed decision. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance markSwitchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

open Alarm.Mass Set OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {t : ℝ}

theorem post_mark_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (d : Family m) :
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      a.Origin W φ L B → ∀ j < a.r.k, priorSafe a P (j+1) →
      let X := a.r.logPoint (j+1)
      |prefixJ P a (j+1) X - prefixJ P a j X| < ε := by
  intro ε hε
  obtain ⟨C,N₀,hC,hc⟩ := Mark.last_jump_slow q
  obtain ⟨K,γ,hK,hγ,hout⟩ := outgoing_spread W φ m L B d.profiles
  have hh := Mark.billJ_small.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hout,eventually_ge_atTop N₀,hh.eventually (gt_mem_nhds hε)]
    with N hn hn₀ hsmall
  intro a ha ho j hj hp X
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i (hi.trans (Nat.lt_succ_self _))).safe⟩
  have he : X = OffBall.Source.decision b := by
    unfold X
    rw [Mesh.logPoint,min_eq_left hj]
    rfl
  rw [he]
  obtain ⟨⟨p⟩,_⟩ := hn ho ha j hj (decision_time b)
  apply lt_of_le_of_lt _ hsmall
  rw [← ha]
  exact hc (v:=b) ho d.moving (ha.symm ▸ hn₀) (hp j (Nat.lt_succ_self _)).safe p

end Critical.Shield.Method
