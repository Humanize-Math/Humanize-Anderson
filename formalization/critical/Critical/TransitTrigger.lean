import Critical.TransitCourse
import Critical.TransitWideSelect

noncomputable section
namespace Critical.Shield.Alarm.Course
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitTriggerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {s : Seed.Plan β} {m : Method s.setup}
  (b : Course (Space Ω) m) (P : ProbabilityMeasure Ω)

open Vary.Gauge Selection

/-- Spatial fourth moments have to hold on the whole testing ball.
The event can depend on the cell and the layer. -/
def probeRisk (f j : ℕ) (u : Fin (b.r.tiles j).n) : Set (Space Ω) :=
  let t := b.r.t (j+1)
  let w := Real.sqrt t
  {z | ∃ y, dist y ((b.r.tiles j).center u) ≤ w ∧
    ∃ l, b.i.length^f*(t/(10*s.setup.δ))^2 <
      fourth (resolved (Local.op (sensorRef s.setup b.a) ((b.pre j).A z) t) ((m.probes w).p l y))}

def LowRisk (f : ℕ) : Prop :=
  ∀ j < b.r.k, ∀ u, (supply P).real (b.probeRisk f j u) ≤
    Real.exp (-(|m.badRate|+13)*b.i.length)

variable {b P} {L B J A : ℝ} {j f : ℕ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}

theorem cover_fault (hd : Half.Domain W φ m L B J A b)
    (hj : j < b.r.k) (hprior : priorSafe b P j) (u : Fin (b.r.tiles j).n) :
    ∃ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B),
      v.p.i.length = b.i.length ∧ Unbalanced.Covered W φ m L B J A v ∧
        fault b f j u ⊆ (row v).failures (Shield.Frozen.margin m.H) ∪ b.probeRisk f j u := by
  let v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨b,hd.record.origin,j,hj,u,fun i hi => (hprior i hi).safe⟩
  refine ⟨v,rfl,⟨hd,hprior⟩,?_⟩
  rintro z ⟨y,hy,h|h⟩
  · have hs : Screen.Lower b.a (Screen.form ((b.pre j).A z)) (b.r.t (j+1)) (10*s.setup.δ) :=
      ((row v).spot z).gap
    have h₀ := mul_pos (by norm_num : (0:ℝ) < 10) s.setup.pos
    refine Or.inl ⟨y,hy,?_⟩
    exact Frozen.compare_margin b.a h₀ s.setup.small (b.r.pos _) (b.pre j) hs
      (m.probes (Real.sqrt (b.r.t (j+1)))) h
  exact Or.inr ⟨y,hy,h⟩

private theorem combine (D : ℝ) {v : ℝ} (hv : 1 ≤ v) :
    Real.exp (-(D+13)*v) + Real.exp (-(D+13)*v) ≤ Real.exp (-(D+12)*v) := by
  rw [← two_mul,show -(D+12)*v = v+ -(D+13)*v by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hv,Real.add_one_le_exp v])
    (Real.exp_pos _).le

theorem confirm (h : Unbalanced.Screens W φ m L B (|m.badRate|+13))
    (bounds : SurveyBounds W φ m (L+1) B (Half.Domain W φ m L B J A) (|m.badRate|+12)) :
    ∀ᶠ N in atTop, ∀ b : Course (Space Ω) m, N ≤ b.i.length →
      Half.Domain W φ m L B J A b → ∀ {f : ℕ}, b.LowRisk P f → passes b P f := by
  obtain ⟨T,ht⟩ := bounds.trust
  filter_upwards [h J A,eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N hu ht' hn
  intro b hb hd f hq j hj u
  have hp : priorSafe b P j := fun i hi => ht b hd (ht'.trans hb) i (hi.trans hj)
  obtain ⟨v,hv,he,hf⟩ := cover_fault (f := f) hd hj hp u
  have hh := hu v (hb.trans hv.ge) he
  rw [hv,← neg_mul] at hh
  exact (measureReal_mono hf).trans ((measureReal_union_le _ _).trans
    ((add_le_add hh (hq _ hj _)).trans (combine _ (hn.trans hb))))

end Critical.Shield.Alarm.Course
