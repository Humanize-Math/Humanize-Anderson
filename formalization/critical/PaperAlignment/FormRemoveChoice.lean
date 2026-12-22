import PaperAlignment.FormArcSample
import PaperAlignment.FormRemovePrice

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRemovalSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Removal

variable {x : ℕ → ℝ} {F : ℕ → ℕ → Set (ℕ → Ω)}

def Avoids (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ)
    (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (F : ℕ → ℕ → Set (ℕ → Ω)) (zero : Bool) :=
  ∃ Z : ℕ → Set (ℕ → Ω), Reduction P E Z ∧
    (∀ j, ∀ᶠ n in atTop, ∀ z ∈ Z n, z ∉ F j n) ∧ ArcSample W φ L B H f x p Z zero

theorem ArcFrames.eliminate (hs : ArcFrames W φ m L B H rates)
    (hx : Along f x) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates)
    (ht : Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0))
    (h₀ : 0 ≤ p) (hH : p < H) (hE : SourcePrice P f p E) (hF : Cheap P f p F) :
    Avoids W φ L B H f x p E F false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        Avoids W φ L B H f x p E F true := by
  obtain ⟨Z,hZ,hz⟩ := Removal.reduce hl hE hF
  obtain ⟨hu,hv⟩ := hs J f x hx hl ha ht p h₀ hH Z (hZ.price hl hE)
  refine ⟨⟨Z,hZ,hz,hu⟩,?_⟩
  intro A κ γ hk hg hw
  obtain ⟨e,he,h⟩ := hZ.relative (A := A) hl hg (hw.mono fun _ h => h.2)
  refine ⟨Z,hZ,hz,hv A κ e hk he ?_⟩
  filter_upwards [hw,h] with n hn hm
  exact ⟨hn.1,hm⟩

end Critical.Shield.Alarm.Selection
