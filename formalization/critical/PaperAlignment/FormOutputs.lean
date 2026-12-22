import PaperAlignment.FormAny
import PaperAlignment.FormBank

/-! A physical realization of both kinds of weak limits at the
requested smoothing time. The old bilinear error bound at 1/4 is
retained as well, along the same subsequence. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
variable {p : ℝ} {γ : ℕ → ℝ} {A : ℕ → Set (Space Ω)}

variable {θ : ℝ} {hθ : 0 < θ}


namespace PaperChoice
variable (b : PaperChoice W φ v H p E)

abbrev records := (v ∘ b.σ) ∘ b.selected.ρ

structure Measured (b : PaperChoice W φ v H p E) (hθ : 0 < θ) where
  ξ : ℕ → ℕ
  mono : StrictMono ξ
  T : ℕ → RealOp
  D : ℕ → RealOp
  event : ∀ n, b.selected.ω (ξ n) ∈ E (b.σ (b.selected.ρ (ξ n)))
  potential : ∀ j f g,
    Tendsto (fun n => ⟪(b.records (ξ n)).observedAt j hθ (b.selected.ω (ξ n)) f,g⟫_ℝ)
      atTop (𝓝 ⟪T j f,g⟫_ℝ)
  marked : ∀ j f g,
    Tendsto (fun n => ⟪b.selected.operators.x.response hθ f j (ξ n),
      b.selected.operators.x.response hθ g j (ξ n)⟫_ℝ) atTop (𝓝 ⟪f,D j g⟫_ℝ)
  scalar : ∀ f g, Tendsto (fun j => ⟪f,D j g⟫_ℝ) atTop
    (𝓝 (Mark.scalarJ b.x b.M*⟪f,g⟫_ℝ))

theorem measure (hθ : 0 < θ) : Nonempty (b.Measured hθ) := by
  let x := b.selected.operators.x
  have hr (n) : (b.records n).p.Origin W φ (L+1) B := (b.records n).allowed
  have hj : Tendsto (fun n => (b.records n).j) atTop atTop :=
    b.tests.s.timing.steps.comp b.selected.mono.tendsto_atTop
  have hp : Tendsto (fun n => (windows b.records b.selected.ω n).L) atTop atTop := by
    simpa only [one_div] using Visit.period (b := b.records)
      b.selected.sparse.large (fun n => (hr n).high)
  have hu : 0 ≤ Mark.scalarJ b.x b.M := b.tests.d.nonnegative.trans_eq b.tests.scalar
  have ho := Alarm.Series.change_heat (x := x) hr hj hp b.tests.d.pos hθ hu
    b.selected.operators.marked b.marked
  obtain ⟨ρ,D,hm,hd⟩ := x.select_full_marks hr hj hp hθ
  have hs := Alarm.Series.limit_full_marks (x := x) hθ hm hd ho
  obtain ⟨τ,T,ht,hT⟩ := (x.sub hm).observe (fun n => hr (ρ n))
    (hp.comp hm.tendsto_atTop) (hj.comp hm.tendsto_atTop) hθ
  refine ⟨⟨ρ ∘ τ,hm.comp ht,T,D,fun n => b.selected.event _,?_,
    fun j f g => (hd j f g).comp ht.tendsto_atTop,hs⟩⟩
  intro j f g
  refine (hT j f g).congr' (.of_forall fun n => ?_)
  rw [← (x.sub hm).observedAt]
  rfl

theorem Measured.energy {b : PaperChoice W φ v H p E}
    (a : b.Measured hθ) (hs : b.square hθ) :
    Rows.CompactEnergy (b.records ∘ a.ξ) hθ (b.selected.ω ∘ a.ξ) := by
  obtain ⟨K,hK,hh⟩ := hs
  exact ⟨K,hK,fun d M hM => a.mono.tendsto_atTop.eventually (hh d M hM)⟩

end PaperChoice
end Critical.Shield.Method

#print axioms Critical.Shield.Method.PaperChoice.measure