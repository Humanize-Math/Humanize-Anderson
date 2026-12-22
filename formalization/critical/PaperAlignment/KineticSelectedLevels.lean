import PaperAlignment.KineticRetainedHistory
import PaperAlignment.KineticEffectiveLimit

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualTierSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

variable {ι : ℕ → ℕ} {s : Ratio}

namespace Recovery

variable (o : MovingHistory b a z ι s)

theorem marked (f : EuclideanRealL2) :
    (history o).Marks ζ₀.pos.le f (Mark.scalarJ b.x b.M) := by
  have he := o.scalar f f
  rw [real_inner_self_eq_norm_sq] at he
  refine tendsto_rareIteratedLimit_of_fixed_limits (fun d => ?_) he
  refine (o.marked d f f).congr' (.of_forall fun n => ?_)
  rw [real_inner_self_eq_norm_sq]
  change _ = (prior a z ι s d n).mark ζ₀.pos.le f ^ 2
  rw [prior,Step.reframe_mark,actual_mark]
  rfl

theorem light (k : RareWeakPDETest) :
    (history o).Light ζ₀.pos.le k.asLp := by
  let U d n := transported (s.positive n)
    ((sample a ι n).observedAt d ζ₀.pos (input a z ι n))
  have hv : Tendsto (fun l : ℕ × ℕ => ⟪U l.1 l.2 k.asLp,k.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 (∫ y, s.profile b y * (k.value y*k.asLp y))) :=
    tendsto_rareIteratedLimit_of_fixed_limits (fun d => o.potential d _ _) (effective_limit b s k)
  have he := (history o).small.mul hv
  rw [zero_mul] at he
  intro ε hε
  filter_upwards [he.eventually (ge_mem_nhds hε)] with l hl
  refine le_trans (le_of_eq ?_) hl
  change (prior a z ι s l.1 l.2).cost _ _ =
    (prior a z ι s l.1 l.2).ratio * ⟪U l.1 l.2 k.asLp,k.asLp⟫_ℝ
  rw [prior,Step.reframe_cost,Step.reframe_ratio,actual_cost _ _ _ ζ₀.pos,actual_ratio]
  unfold U
  rw [Critical.Form.Units.paired]
  simp only [Critical.Form.Units.testing]
  rw [← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos (s.positive l.2)).ne']

end Recovery
end Critical.Shield.Alarm.Selection
