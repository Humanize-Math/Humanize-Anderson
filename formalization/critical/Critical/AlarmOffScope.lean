import Critical.AlarmOffForbid

/-! Conditional and unconditional alarm estimates on a physical family.
The induction only assumes the history before the visit under study.
The estimates apply uniformly to every mesh in the family. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmOffScopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall

variable {scope : Course (Space Ω) m → Prop}

structure SurveyBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (H : ℝ) : Prop where
  origin : ∀ a, scope a → a.Origin W φ L B
  family : Nonempty (Family m)
  trust : ∃ T : ℝ, ∀ a, scope a → T ≤ a.i.length → priorSafe a P a.r.k
  forbid : ∃ κ > 0, ∃ T : ℝ,
      ∀ (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)),
      T ≤ v.p.i.length → ¬ OffBall.Trial W φ v A κ κ H

theorem SurveyBounds.small (h : SurveyBounds W φ m L B scope H) :
    ∃ κ > 0, ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (b : Mesh q.setup N (micro L B i)), T ≤ i.length →
      scope (physical W φ m L B N i c x hG hn b) → m.SmallInput W φ i b hn hG c κ κ H := by
  obtain ⟨κ,hκ,T,hT⟩ := h.forbid
  obtain ⟨D,hD⟩ := h.trust
  refine ⟨κ,hκ,max T D,?_⟩
  intro N i c x G hG hn b ht hs
  by_contra hf
  obtain ⟨v,A,hi,ha⟩ := OffBall.failed W φ hs (hD _ hs (le_of_max_le_right ht)) hf
  exact hT v A (by rw [hi]; exact le_of_max_le_left ht) ha

theorem SurveyBounds.uniform (h : SurveyBounds W φ m L B scope H) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG ∧
        ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) j, j < r.k →
          ∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
            (m.loose W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
              ((r.tiles j).center u)) ≤ deviation i x (micro L B i) (r.t (j+1)) := by
  obtain ⟨T,ht⟩ := h.trust
  refine ⟨T,?_⟩
  intro N i c x G hG hi hf
  exact ⟨fun hn r j hk => (ht _ (hf hn r) hi j hk).safe,
    fun hn r j hk => ht _ (hf hn r) hi j hk⟩

def ActiveDomain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (a : Course (Space Ω) m) : Prop :=
  AdmissibleRecord W φ q m L B J a ∧
    withinCap a P (rates.height φ β J * (coupling a.i.strength a.i.ε)^2) a.r.k

theorem ActiveDomain.observed {a : Course (Space Ω) m}
    (h : ActiveDomain W φ q m L B J rates a) {j : ℕ} (hj : j < a.r.k)
    (hp : priorSafe a P j) : ObservedRecord W φ q m L B J rates a j :=
  ⟨h.1,hp,fun l hl => h.2 l (hl.trans_le hj)⟩

theorem PeelControl.off_scope (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    SurveyBounds W φ m (L+1) B (ActiveDomain W φ q m L B J rates) H := by
  obtain ⟨_,u⟩ := h.prefix
  refine ⟨fun _ ha => ha.1.origin,⟨d⟩,?_,?_⟩
  · obtain ⟨T,ht⟩ := (u.priorComplete hl hb d hk'
      (fun _ => h.retained_anchors hb d)).uniform hT hh hk hK
    exact ⟨T,fun a ha hn => ht _ ha.1.origin hn _ le_rfl (fun _ hj => ha.observed hj)⟩
  obtain ⟨κ,hκ,T,ht⟩ := h.off_forbid hl hb d hH hc hT hh hk hK hk'
  refine ⟨κ,hκ,T,?_⟩
  intro v A hl hfail
  let v' : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨v.p,v.allowed.1.origin,v.j,v.inside,v.u,v.past⟩
  exact ht v' A hl (v.allowed.observed v.inside hfail.1) hfail

end Critical.Shield.Method

