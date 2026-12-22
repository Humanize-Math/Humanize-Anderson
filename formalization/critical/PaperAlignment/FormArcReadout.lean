import PaperAlignment.FormArcJoint
import PaperAlignment.FormArcPrepend
import PaperAlignment.FormUnitView

/-! Joint conclusions in observation units. Level zero is the
observation. Level one is the latest inserted correction. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReadoutSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open ArcRead
variable {ι : ℕ → ℕ} {s : Ratio}

structure ArcOutput (b : ThermalChoice W φ v H p X) (a : b.Spatial)
    (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio) (x : ℕ → ℝ)
    (hx : ∀ n, x n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)) where
  mono : StrictMono ι
  scaled : ∀ n, s.r n*(b.records (a.ξ (ι n))).radius = Real.exp (x (ι n))
  source : SourceLimits b a z
  past : MovingHistory b a z ι s
  current : ArcRead.Limits ζ₀.pos (sequenceAt b a z x hx ∘ ι)

namespace ArcOutput
variable {x : ℕ → ℝ}
    {hx : ∀ n, x n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)}
    (o : ArcOutput b a z ι s x hx)

def levels (s : Ratio) (b : ThermalChoice W φ v H p X) := newest 1 (s.η b)

def potentials := newest o.current.V (fun j => transported s.pos (b.selected.operators.T j))

def marks := newest o.current.D (fun j => conjugate s.pos (a.D j))

theorem error : Weighted.PaperError o.potentials (s.profile b)
    (fun j => ζ₀.σ * (levels s b j)^2) (levels s b) :=
  Critical.Form.Units.prepend o.current.V o.past.error

theorem scalar (f g : EuclideanRealL2) :
    Tendsto (fun j => ⟪f,o.marks j g⟫_ℝ) atTop (𝓝 (Mark.scalarJ b.x b.M*⟪f,g⟫_ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact o.past.scalar f g

theorem latest_post (f g : EuclideanRealL2) :
    Tendsto (fun n => ⟪f,Critical.Form.Units.inverse (s.positive n)
      (sequenceAt b a z x hx (ι n)).start g⟫_ℝ) atTop
      (𝓝 ⟪f,Critical.Form.Units.inverse s.pos o.current.Q g⟫_ℝ) :=
  inverse_limit s.pos s.positive s.limit o.current.post f g

include o in
theorem time : Tendsto (fun n =>
    let w := b.records (a.ξ (ι n))
    Seed.elapsed w.p.i w.p.τ (radiusTime (x (ι n)))) atTop (𝓝 (1+b.x-b.M)) :=
  observed_clock o.mono o.scaled

include o in
theorem same_units (n : ℕ) :
    let w := b.records (a.ξ (ι n))
    let u := restore W (z (a.ξ (ι n)))
    let v := ArcRead.window w.p (w.j+1) (x (ι n)) w.site.z u
    ∀ f : EuclideanRealL2, (w.site.window u).view.adjoint (Critical.Form.Units.testing
      (s.positive n) f) = v.view.adjoint f := by
  intro w u v
  refine test_change (w := w.site.window u) (v := v) (s.positive n) ?_ rfl
  change Real.exp (x (ι n))^2 = (s.r n)^2 * w.time
  rw [← o.scaled n,mul_pow,Visit.radius,Real.sq_sqrt (show 0 ≤ (b.records (a.ξ (ι n))).time from (w.p.r.pos _).le)]

end ArcOutput
end Critical.Shield.Alarm.Selection
