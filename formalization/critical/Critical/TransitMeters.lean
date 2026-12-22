import Critical.TransitEvidence

/-! The spatial estimates and the clock enter at the actual cutoff
length. Mesh horizons between one half of that length and the full
length are allowed, with no change of the final insertion. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D MeasureTheory FixedMass Alarm Filter
open scoped FixedMass
local instance transitMetersCourseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β : ℝ} {s : Seed.Plan β} {m : Method s.setup}
  {L B J A : ℝ}

def Typical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (L B J A : ℝ)
    (b : Course (Space Ω) m) :=
  Domain W φ m L B J A b ∧ |b.x| ≤ 1/Real.sqrt b.i.length

def OnCourses (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (L B J A : ℝ)
    (f : Course (Space Ω) m → Prop) : Prop :=
  ∀ᶠ N in atTop, ∀ b : Course (Space Ω) m, b.i.length = N → Typical W φ m L B J A b → f b

structure Readings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (L B J A ρ : ℝ) (f : ℕ) : Prop where
  localTest : OnCourses W φ m L B J A (fun b => b.LocalFourth P f)
  globalTest : OnCourses W φ m L B J A (fun b => b.PlainFourth P f)
  balance : OnCourses W φ m L B J A
    (fun b => |b.massFactor P - b.quarter| ≤ b.i.length^(-ρ)/16)

end Critical.Shield.Method.Half

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitMetersInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

open Half Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}

theorem testing_courses
    (bounds : SurveyBounds W φ m (q.L+1) B (Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (o : Half.Readings W φ m q.L B J A ρ f) :
    ∀ᶠ S : ℝ in atTop, q.CourseTests (P := P) d s m (Typical W φ m q.L B J A) ρ S (f+1) f := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    ((o.localTest.and o.globalTest).and o.balance)
  filter_upwards [Course.confirm screens bounds,eventually_ge_atTop T,eventually_ge_atTop (4:ℝ)]
    with S hh hu hS
  intro b hb h₀ h₁ h₂ h₃
  have he := h₀.trans h₂
  have ha := ht _ (hu.trans he)
  have hl := ha.1.1 b rfl hb
  have hg := ha.1.2 b rfl hb
  refine ⟨hh b he hb.1 hl.risk,hg.tail hS h₁ h₂ h₃,(ha.2 b rfl hb).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.rpow_le_rpow_of_nonpos (by linarith only [hS]) he (neg_nonpos.mpr hρ.le)

variable {q φ W d B s m mesh} {scope scope' : Course (Space Ω) m → Prop}
    {N x t S a : ℝ} {p : Record.Point N q.L} {l : ℕ} {D : Set ℝ}

theorem ProbesAlong.typical
    (h : q.ProbesAlong φ W d B s m (Domain W φ m q.L B J A) p l D)
    (hx : |p.i.y*Real.sqrt p.G.det/N-1| ≤ 1/Real.sqrt N) :
    q.ProbesAlong φ W d B s m (Typical W φ m q.L B J A) p l D := by
  intro c hc hn r
  refine ⟨h c hc hn r,?_⟩
  change |p.i.y*Real.sqrt p.G.det/N-1| ≤ 1/Real.sqrt p.i.length
  rw [p.size.length]
  exact hx

theorem Probed.widen (h : q.Probed φ W d B s m mesh scope p l x ρ S a f)
    (hh : ∀ b, scope b → scope' b) : q.Probed φ W d B s m mesh scope' p l x ρ S a f := by
  intro hr hn
  obtain ⟨h₁,h₂⟩ := h hr hn
  refine ⟨?_,h₂⟩
  intro c hc
  obtain ⟨hb,he⟩ := h₁ c hc
  exact ⟨fun h r => hh _ (hb h r),he⟩

theorem ProbedAround.widen (h : q.ProbedAround φ W d B s m mesh scope p l t ρ S a f)
    (hh : ∀ b, scope b → scope' b) : q.ProbedAround φ W d B s m mesh scope' p l t ρ S a f :=
  ⟨h.1.widen hh,h.2.widen hh⟩

end Critical.Trajectory.Chart
