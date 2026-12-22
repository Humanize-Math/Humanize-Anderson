import PaperAlignment.FormArcSequence
import PaperAlignment.FormUnitHistory
import PaperAlignment.FormUnitClock
import PaperAlignment.FormUnitSquares

/-! Put the actual observation and the earlier faces on the same extracted subsequence. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJointSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def follow (w : Visit (supply P) (CourseRange W φ m L B))
    (ω : Space Ω) (x : ℝ) (hx : x ∈ w.p.r.arc (w.j+1)) :
    Slice W φ m (L+1) B :=
  ⟨w.p,w.j+1,x,w.site.z,ω,w.allowed,w.inside,hx⟩

def sequenceAt (b : ThermalChoice W φ v H p X) (a : b.Spatial) (z : ℕ → ℕ → Ω)
    (x : ℕ → ℝ)
    (hx : ∀ n, x n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)) (n : ℕ) :=
  follow (b.records (a.ξ n)) (restore W (z (a.ξ n))) (x n) (hx n)

theorem SourceLimits.extract_arc (l : SourceLimits b a z) (x : ℕ → ℝ)
    (hx : ∀ n, x n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1)) :
    ∃ (ι : ℕ → ℕ) (s : Ratio), StrictMono ι ∧
      (∀ n, s.r n*(b.records (a.ξ (ι n))).radius = Real.exp (x (ι n))) ∧
      MovingHistory b a z ι s ∧ Nonempty (ArcRead.Limits ζ₀.pos (sequenceAt b a z x hx ∘ ι)) := by
  let w n := b.records (a.ξ n)
  let r n := Real.exp (x n)/(w n).radius
  have hr (n) : r n ∈ Icc (1:ℝ) 2 := ArcRead.ratio (a := (w n).p) (w n).inside (hx n)
  obtain ⟨c,hc,τ,hτ,he⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨ρ,hρ,hh⟩ := ArcRead.extract ζ₀.pos (sequenceAt b a z x hx ∘ τ)
  let ι := τ ∘ ρ
  let s : Ratio := ⟨r ∘ ι,fun n => hr (ι n),c,hc,he.comp hρ.tendsto_atTop⟩
  refine ⟨ι,s,hτ.comp hρ,?_,l.history (hτ.comp hρ) s,hh⟩
  exact fun n => div_mul_cancel₀ _ (w (ι n)).radius_pos.ne'

theorem observed_clock (hi : StrictMono ι) {x : ℕ → ℝ}
    (h : ∀ n, s.r n*(b.records (a.ξ (ι n))).radius = Real.exp (x (ι n))) :
    Tendsto (fun n =>
      let w := b.records (a.ξ (ι n))
      Seed.elapsed w.p.i w.p.τ (radiusTime (x (ι n)))) atTop (𝓝 (1+b.x-b.M)) := by
  refine (s.clock b a hi).congr' (.of_forall fun n => ?_)
  dsimp only [radiusTime]
  rw [h]

end Critical.Shield.Alarm.Selection
