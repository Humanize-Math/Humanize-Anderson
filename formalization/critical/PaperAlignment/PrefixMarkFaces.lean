import PaperAlignment.PrefixMarkSeed
import PaperAlignment.PrefixMarkSwitch
import PaperAlignment.PrefixMarkSegment

/-! The marked asymptotic holds up to each observation and on both sides
of every insertion. The terminal slot has zero length. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance markFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def MarksOnFaces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a → ∀ j ≤ a.r.k, priorSafe a P j →
    ∀ t ∈ a.r.arc j,
    nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      |prefixJ P a j t - Mark.scalarJ a.x (prefixCoordinate a t)| < ε

theorem PeelControl.uniform_face_mark (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    MarksOnFaces W φ m L B J rates := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [h.uniform_mark_segment d.profiles _ he,
      uniform_mark_initial W φ m L J hb d _ he,
      h.uniform_mark_before hb d _ he,post_mark_cost W φ m (L+1) B d _ he]
    with N hs hi hu hjump a ha hr j hj hp t ht hc
  have h₁ : |prefixJ P a j t - prefixJ P a j (a.r.logPoint j)| < ε/3 := by
    rcases hj.eq_or_lt with h'|h'
    · subst j
      rw [a.r.last_arc,Set.mem_singleton_iff] at ht
      rw [ht,sub_self,abs_zero]
      exact he
    exact hs ha hr j h' hp t ht hc
  refine (abs_sub_le _ (prefixJ P a j (a.r.logPoint j)) _).trans_lt ?_
  cases j with
  | zero =>
    let b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
      ⟨a,hr.origin,0,hr.steps,(a.r.tiles 0).label 0,fun j hj => (hp j hj).safe⟩
    have hh : |t-a.r.logPoint (0+1)| ≤ 1 := by
      have hh := a.r.log_rise_le (j:=0) hr.steps
      have hh' : t ∈ Icc (a.r.logPoint 0) (a.r.logPoint (0+1)) := ht
      exact abs_le.mpr ⟨by linarith only [hh,hh'.1],by linarith only [hh'.2]⟩
    have h₂ : |prefixJ P a 0 (a.r.logPoint 0) - Mark.scalarJ a.x (prefixCoordinate a t)| < ε/3 :=
      hi b ha ⟨hr,rfl⟩ t hh
    exact (add_lt_add h₁ h₂).trans (by linarith)
  | succ i =>
    have h' : i < a.r.k := hj
    let b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
      ⟨a,hr.origin,i,h',(a.r.tiles i).label 0,fun j hj => (hp j (hj.trans (Nat.lt_succ_self _))).safe⟩
    have hh : |t-a.r.logPoint (i+1)| ≤ 1 := by
      rcases hj.eq_or_lt with h''|h''
      · rw [h'',a.r.last_arc,Set.mem_singleton_iff] at ht
        rw [show i+1 = a.r.k from h'',ht,sub_self,abs_zero]
        exact zero_le_one
      have hh := a.r.log_rise_le h''
      have hh' : t ∈ Icc (a.r.logPoint (i+1)) (a.r.logPoint (i+1+1)) := ht
      exact abs_le.mpr ⟨by linarith only [hh'.1],by linarith only [hh,hh'.2]⟩
    have h₂ := hjump a ha hr.origin i h' hp
    have h₃ : |prefixJ P a i (a.r.logPoint (i+1)) - Mark.scalarJ a.x (prefixCoordinate a t)| < ε/3 :=
      hu b ha ⟨hr,fun j hj => hp j (hj.trans (Nat.lt_succ_self _)),hc.1⟩ t hh
    refine (add_lt_add h₁ ((abs_sub_le _ (prefixJ P a i (a.r.logPoint (i+1))) _).trans_lt
      (add_lt_add h₂ h₃))).trans_eq ?_
    ring

end Critical.Shield.Method
