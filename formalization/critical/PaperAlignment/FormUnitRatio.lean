import PaperAlignment.FormUnitMarked

/-! Simultaneous weak limits and weighted bound for all preceding levels, in moving observation units. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movingSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Ratio where
  r : ℕ → ℝ
  each : ∀ n, r n ∈ Icc (1:ℝ) 2
  c : ℝ
  closed : c ∈ Icc (1:ℝ) 2
  limit : Tendsto r atTop (𝓝 c)

namespace Ratio
variable (s : Ratio)

omit ζ₀ in
theorem pos : 0 < s.c := zero_lt_one.trans_le s.closed.1

omit ζ₀ in
theorem positive (n : ℕ) : 0 < s.r n := zero_lt_one.trans_le (s.each n).1

def η (b : ThermalChoice W φ v H p X) (d : ℕ) :=
  Real.sqrt (b.selected.operators.x.depth d)/s.c

def profile (b : ThermalChoice W φ v H p X) := dilate s.pos b.profile

theorem norm (b : ThermalChoice W φ v H p X) : ‖s.profile b‖^2 ≤ 2*p*Alarm.variance b.M := by
  rw [profile,LinearIsometry.norm_map]
  exact b.size

theorem profile_zero (h : b.profile = 0) : s.profile b = 0 := by rw [profile,h,map_zero]

theorem uniform (b : ThermalChoice W φ v H p X) :
    Weighted.PaperError (fun j => transported s.pos (b.selected.operators.T j))
      (s.profile b) (fun j => ζ₀.σ * (s.η b j)^2) (s.η b) := by
  have hh := (congrArg (fun t => Weighted.UniformError b.selected.operators.T b.profile
    (fun j => t * b.selected.operators.x.depth j)
    (fun j => Real.sqrt (b.selected.operators.x.depth j))) b.tests.heat).mp b.selected.error
  have he : (fun j => ζ₀.σ * (s.η b j)^2) =
      fun j => ζ₀.σ * b.selected.operators.x.depth j / s.c^2 := by
    funext j
    rw [η,div_pow,Real.sq_sqrt (b.selected.operators.x.depth_pos j).le,mul_div_assoc]
  rw [he]
  exact (Critical.Form.Units.weighted s.pos s.closed.1 hh).paper

end Ratio
end Critical.Shield.Alarm.Selection
