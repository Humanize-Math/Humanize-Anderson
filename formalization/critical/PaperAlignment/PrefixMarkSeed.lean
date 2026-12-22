import PaperAlignment.PrefixMarkUniform

/-! Initial marked mass and all completed pre-change observations. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance prefixMarkSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Visit₀" => Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)

theorem PeelControl.uniform_mark_before (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ b : Visit₀, b.p.i.length = N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ t : ℝ, |t-b.p.r.logPoint (b.j+1)| ≤ 1 →
      |prefixJ P b.p b.j (b.p.r.logPoint (b.j+1)) -
        Mark.scalarJ b.p.x (prefixCoordinate b.p t)| < ε := by
  refine mark_uniform_test (W:=W) (φ:=φ) (m:=m) (L:=L) (B:=B)
    (fun b => ObservedRecord W φ q m L B J rates b.p b.j)
    (fun b => prefixJ P b.p b.j (b.p.r.logPoint (b.j+1))) ?_
  intro v hv ha x M hx hm hp
  exact (h.completed_mark_limit hb d hv ha hx hm hp).congr'
    (.of_forall fun n => (prefixJ_before (v n)).symm)

theorem uniform_mark_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hb : 0 < B) (d : Family m) :
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop,
    ∀ b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B), b.p.i.length = N →
      (AdmissibleRecord W φ q m L B J b.p ∧ b.j = 0) →
      ∀ t : ℝ, |t-b.p.r.logPoint (b.j+1)| ≤ 1 →
      |prefixJ P b.p 0 (b.p.r.logPoint 0) -
        Mark.scalarJ b.p.x (prefixCoordinate b.p t)| < ε := by
  refine mark_uniform_test (W:=W) (φ:=φ) (m:=m) (L:=L) (B:=B)
    (fun b => AdmissibleRecord W φ q m L B J b.p ∧ b.j = 0)
    (fun b => prefixJ P b.p 0 (b.p.r.logPoint 0)) ?_
  intro v hv ha x M hx hm hp
  have hc := mark_near_coordinate hv hm (s:=fun n => (v n).p.r.logPoint 0) (by
    intro n
    have hu := (v n).p.r.log_rise_le (v n).inside
    have hl := (v n).p.r.logPoint_mono (Nat.zero_le ((v n).j+1))
    have hj : (v n).p.r.logPoint (v n).j = (v n).p.r.logPoint 0 := by rw [(ha n).2]
    exact abs_le.mpr ⟨by linarith only [hu,hj],by linarith only [hl]⟩)
  simp only [prefixCoordinate,sub_self,zero_div,sub_zero] at hc
  have he := tendsto_nhds_unique (hx.const_add 1) hc
  have hu := Mark.initialJ_limit d.profiles d.moving hv (by positivity) hb
    (Boot.size_record hv (fun n => (ha n).1))
  rw [Mark.scalarJ,he,div_self hp.ne',Real.one_rpow]
  exact hu.congr' (.of_forall fun n => (prefixJ_initial (v n)).symm)

end Critical.Shield.Method
