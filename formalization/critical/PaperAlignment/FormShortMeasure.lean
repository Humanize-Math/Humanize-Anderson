import PaperAlignment.FormOutputs
import PaperAlignment.FormPaperTest
import PaperAlignment.FormShortSquares

/-! The tested limit itself obeys the weighted estimate with the
paper supremum norm at the specified fraction. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance shortFieldMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable [ζ₀ : PrefixWidth]

namespace ThermalChoice
variable (b : ThermalChoice W φ v H p E)

abbrev records := (v ∘ b.σ) ∘ b.selected.ρ

structure Measured (b : ThermalChoice W φ v H p E) where
  ξ : ℕ → ℕ
  mono : StrictMono ξ
  D : ℕ → RealOp
  event : ∀ n, b.selected.ω (ξ n) ∈ E (b.σ (b.selected.ρ (ξ n)))
  potential : ∀ j f g,
    Tendsto (fun n => ⟪(b.records (ξ n)).observedAt j ζ₀.pos (b.selected.ω (ξ n)) f,g⟫_ℝ)
      atTop (𝓝 ⟪b.selected.operators.T j f,g⟫_ℝ)
  marked : ∀ j f g,
    Tendsto (fun n => ⟪b.selected.operators.x.response ζ₀.pos f j (ξ n),
      b.selected.operators.x.response ζ₀.pos g j (ξ n)⟫_ℝ) atTop (𝓝 ⟪f,D j g⟫_ℝ)
  scalar : ∀ f g, Tendsto (fun j => ⟪f,D j g⟫_ℝ) atTop
    (𝓝 (Mark.scalarJ b.x b.M*⟪f,g⟫_ℝ))

theorem measure : Nonempty (b.Measured) := by
  let x := b.selected.operators.x
  have hr (n) : (b.records n).p.Origin W φ (L+1) B := (b.records n).allowed
  have hj : Tendsto (fun n => (b.records n).j) atTop atTop :=
    b.tests.s.timing.steps.comp b.selected.mono.tendsto_atTop
  have hp : Tendsto (fun n => (windows b.records b.selected.ω n).L) atTop atTop := by
    simpa only [one_div] using Visit.period (b := b.records)
      b.selected.sparse.large (fun n => (hr n).high)
  have hu : 0 ≤ Mark.scalarJ b.x b.M := b.tests.d.nonnegative.trans_eq b.tests.scalar
  have ho := Alarm.Series.change_heat (x := x) hr hj hp b.tests.d.pos ζ₀.pos hu
    b.selected.operators.marked b.marked
  obtain ⟨ρ,D,hm,hd⟩ := x.select_full_marks hr hj hp ζ₀.pos
  have hs := Alarm.Series.limit_full_marks (x := x) ζ₀.pos hm hd ho
  refine ⟨⟨ρ,hm,D,fun n => b.selected.event _,?_,hd,hs⟩⟩
  intro j f g
  refine ((b.selected.operators.potential j f g).comp hm.tendsto_atTop).congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [← b.selected.operators.x.observedAt]
  have he {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (h : t = t') :
      (b.records (ρ n)).observedAt j ht (b.selected.ω (ρ n)) =
      (b.records (ρ n)).observedAt j ht' (b.selected.ω (ρ n)) := by subst t; rfl
  exact congrArg (fun U : RealOp => ⟪U f,g⟫_ℝ) (he b.tests.s.pos ζ₀.pos b.tests.heat)

theorem paper_error :
    Weighted.PaperError b.selected.operators.T b.profile
      (fun j => ζ₀.σ * b.selected.operators.x.depth j)
      (fun j => Real.sqrt (b.selected.operators.x.depth j)) := by
  have hh := b.selected.error.paper
  exact (congrArg (fun t => Weighted.PaperError b.selected.operators.T b.profile
    (fun j => t * b.selected.operators.x.depth j)
    (fun j => Real.sqrt (b.selected.operators.x.depth j))) b.tests.heat).mp hh

theorem Measured.energy {b : ThermalChoice W φ v H p E}
    (a : b.Measured) (hs : b.square ζ₀.pos) :
    Rows.CompactEnergy (b.records ∘ a.ξ) ζ₀.pos (b.selected.ω ∘ a.ξ) := by
  obtain ⟨K,hK,hh⟩ := hs
  exact ⟨K,hK,fun d M hM => a.mono.tendsto_atTop.eventually (hh d M hM)⟩

end ThermalChoice
end Critical.Shield.Method

#print axioms Critical.Shield.Method.ThermalChoice.measure
