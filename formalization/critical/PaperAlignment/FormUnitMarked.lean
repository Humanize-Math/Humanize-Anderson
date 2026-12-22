import PaperAlignment.FormSourceOutputs
import PaperAlignment.FormUnitTransport
import PaperAlignment.FormShortSpatial

/-! Write the measured marked response as a Gram operator. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology InnerProductSpace
local instance inputGramFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (supply P) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {L B : ℝ} {E : Set (ℕ → Ω)}



open Critical.Form.Units
variable {α : ℝ} (v : Visit (supply P) scope) (d : ℕ) (ha : 0 < α) (u : Space Ω)

def measured : EuclideanRealL2 →L[ℝ] UnitTorusL2 :=
  let U := (v.heatAt d ha).restrictScalars ℝ ∘L (v.site.window u).view.adjoint
  U - (v.inverseAt d u).restrictScalars ℝ ∘L
    (((v.p.pre (v.j-d)).V u).restrictScalars ℝ ∘L U)

def gram : RealOp := (measured v d ha u).adjoint ∘L measured v d ha u

theorem gram_pair (f g : EuclideanRealL2) :
    ⟪f,gram v d ha u g⟫_ℝ = ⟪applied v d ha f u,applied v d ha g u⟫_ℝ := by
  rw [gram,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem gram_limit {w : ℕ → Visit (supply P) scope} {z : ℕ → Space Ω} {U : RealOp}
    {a : ℝ} {r : ℕ → ℝ} (h₀ : 0 < a) (hr : ∀ n, 0 < r n) (h : Tendsto r atTop (𝓝 a))
    (ht : ∀ f g, Tendsto (fun n =>
      ⟪applied (w n) d ha f (z n),applied (w n) d ha g (z n)⟫_ℝ) atTop (𝓝 ⟪f,U g⟫_ℝ))
    (f g : EuclideanRealL2) :
    Tendsto (fun n => ⟪applied (w n) d ha (Critical.Form.Units.testing (hr n) f) (z n),
      applied (w n) d ha (Critical.Form.Units.testing (hr n) g) (z n)⟫_ℝ)
        atTop (𝓝 ⟪f,conjugate h₀ U g⟫_ℝ) := by
  simp only [← gram_pair] at ht ⊢
  exact right_limit h₀ hr h ht f g

end Critical.Shield.Alarm.OffBall
