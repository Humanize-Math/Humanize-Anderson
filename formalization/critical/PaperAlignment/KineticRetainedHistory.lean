import PaperAlignment.KineticReframe

/-! The retained levels for the actual samples of the selection lemma. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance retainedSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

abbrev sample (a : b.Spatial) (ι : ℕ → ℕ) (n : ℕ) := b.records (a.ξ (ι n))

abbrev input (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (n : ℕ) :=
  restore W (z (a.ξ (ι n)))

def chartAt (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio) (n : ℕ) :=
  rescaledWindow ((sample a ι n).site.window (input a z ι n)) (s.positive n)

def pathAt (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (n : ℕ) :
    Track (sample a ι n) (input a z ι n) :=
  Classical.choice (track (W := W) (φ := φ) (L := L+1) (B := B) (sample a ι n).allowed _)

def prior (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio) (d n : ℕ) :
    Step (chartAt a z ι s n) (10*q.setup.δ) :=
  (actual (W := W) (φ := φ) (L := L+1) (B := B) (sample a ι n).allowed
    (pathAt a z ι n) d).reframe (s.positive n)

theorem prior_ratio (a : b.Spatial) (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio) (d n : ℕ) :
    (prior a z ι s d n).ratio = ((sample a ι n).relative d/s.r n)^2 := by
  rw [prior,Step.reframe_ratio,actual_ratio,Visit.relative,div_pow]
  congr 1
  exact (Real.sq_sqrt (div_nonneg ((sample a ι n).stamp_pos d).le
      (show 0 ≤ (sample a ι n).time from ((sample a ι n).p.r.pos _).le))).symm

def history (o : MovingHistory b a z ι s) :
    History (chartAt a z ι s) (10*q.setup.δ) where
  level := prior a z ι s
  time d := (s.η b d)^2
  positive d := sq_pos_of_pos (div_pos
    (Real.sqrt_pos.mpr (b.selected.operators.x.depth_pos d)) s.pos)
  vanishes := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hh := b.selected.operators.x.small.div_const (s.c^2)
    rw [zero_div] at hh
    refine hh.congr' (.of_forall fun j => ?_)
    change _ = (s.η b (j+1))^2
    rw [Ratio.η,div_pow,Real.sq_sqrt (b.selected.operators.x.depth_pos _).le]
    rfl
  ratio d := ((o.radius d).pow 2).congr' (.of_forall fun n => (prior_ratio a z ι s d n).symm)

end Recovery
end Critical.Shield.Alarm.Selection
