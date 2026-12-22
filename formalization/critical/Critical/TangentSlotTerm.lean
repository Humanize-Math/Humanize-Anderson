import Critical.TangentSlotNoise
import Critical.AnnulusGrid

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance slotTermFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 215000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel Even.Pieces Local
variable {U : Set UnitTorus}
local instance slotTermSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotTermBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem region_slot {x : UnitTorus} {R : ℝ} (l : ℕ) (hR : 0 < R)
    (hu : Metric.ball x R ⊆ U) (v : RealTorusL2) :
    InSlot U (Local.region n l x hR v) := by
  intro i
  have he := (Local.tube n l x R).mem.mp (Local.Window.include_mem (Local.tube_open n l x hR) v) i
  have hs : (Local.tube n l x R).S i ⊆ U := by
    simp only [Local.tube]
    split
    · exact hu
    exact empty_subset _
  filter_upwards [he] with y hy h
  exact hy fun hz => h (hs hz)

theorem test_slot {x : UnitTorus} {S : ℝ} (hu : Metric.ball x (S/2) ⊆ U) :
    InSlot U (Local.test n x S) := by
  intro i
  rw [Local.test,oneSlot_apply]
  split
  · exact Local.cell_support _ measurableSet_ball hu
  · filter_upwards [Lp.coeFn_zero (μ := (volume : Measure UnitTorus)) (E := ℝ) (p := 2)]
      with y hy _ using hy

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

theorem Readings.same_term (v : Readings a Γ I A) (d : Stencil Γ I n A)
    (t : Γ) (p : I × I)
    (hr : ∀ u, InSlot U (d.region p.1 t u)) (hc : InSlot U (d.h p.2 t)) :
    ∀ᵐ z ∂twins W U, (v.motion W d).term t p z.1 = (v.motion W d).term t p z.2 := by
  have hf : Measurable (v.F W d p.1 t) := (v.measured_F W d p.1).comp measurable_prodMk_left
  have hu := same_primitive W a hr hf (v.price W d p.1 t).1
  have hh := ((v.realize W d).local_test p.1 t).and ((v.realize W d).identity p.1 t)
  filter_upwards [(Twin.first ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae hh,
    (Twin.second ν₀ (Shield.Alarm.OffBall.rawInfo W U).le).quasiMeasurePreserving.ae hh,hu,same_field W a hr,same_scalar W hc]
    with z h₁ h₂ h₃ h₄ h₅
  simp only [Motion.term,motion,h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅]

end Raw
end Critical.Tangent.Cylindrical

