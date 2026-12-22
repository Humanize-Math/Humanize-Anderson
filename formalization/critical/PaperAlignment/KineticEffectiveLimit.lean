import PaperAlignment.KineticReframe

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance effectiveLimitSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem effective_limit (b : ThermalChoice W φ v H p X) (s : Ratio) (k : RareWeakPDETest) :
    Tendsto (fun j => ⟪transported s.pos (b.selected.operators.T j) k.asLp,k.asLp⟫_ℝ) atTop
      (𝓝 (∫ y, s.profile b y * (k.value y*k.asLp y))) := by
  let x := b.selected.operators.x
  have hw := Critical.Form.Units.weighted s.pos s.closed.1 b.selected.error
  have hd : Tendsto x.depth atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact x.small
  have ht := ((hd.const_mul b.tests.s.α).div_const (s.c^2))
  rw [mul_zero,zero_div] at ht
  have hq := shrink_pos q
  refine hw.test_limit k ht (inv_nonneg.mpr hq.le) hq (shrink_lt q)
    (fun j => div_nonneg (Real.sqrt_nonneg _) s.pos.le) ?_
  intro j
  refine (div_le_self (Real.sqrt_nonneg _) s.closed.1).trans ?_
  simpa only [Alarm.Series.radii,zero_add] using x.radii_small 0 j

end Recovery
end Critical.Shield.Alarm.Selection
