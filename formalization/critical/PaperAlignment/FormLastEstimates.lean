import PaperAlignment.FormLastDiagonal

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lastRowEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open FinalRow

def ArcEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ)
    (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (zero : Bool) :=
  ∃ (Z : ℕ → Set (ℕ → Ω)) (D : ℝ), 0 ≤ D ∧ Reduction P E Z ∧
    (∀ d : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop,
      ∀ z ∈ Z n, Covered W (f n) (x n) z D d M) ∧
    FinalRow.CompactEnergy W f x ζ₀.pos Z ∧ ArcSample W φ L B H f x p Z zero

theorem SparseArc.bounds {C D A c : ℝ}
    (hx : Along f x) (hc : 0 < c) (hg : 0 ≤ p) (hd : 1024 ≤ D)
    (ha : 0 ≤ A) (hu : ∀ᶠ n in atTop, ∀ i ω, FinalRow.peak (f n) (x n) ζ₀.pos i ω ≤ C)
    (h : SparseArc W φ L B H f x p E (excess W f x ζ₀.pos D A p c) zero) :
    ArcEstimates W φ L B H f x p E zero := by
  obtain ⟨Z,T,hT,hr,hv,hm,ho⟩ := h
  exact ⟨Z,T,hT,hr,hm,FinalRow.compact (FinalRow.series hx hc hg hd ha hu hv),ho⟩

theorem ArcFrames.estimates (hs : ArcFrames W φ m L B H rates)
    (hp : PaperPrefixAt W φ m L B T rates) (hm : m.Profiles)
    (hx : Along f x) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates)
    (ht : Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0))
    (h₀ : 0 ≤ p) (hH : p < H) (hE : SourcePrice P f p E)
    (hu : ∀ᶠ n in atTop, AtCap φ rates P J (f n) (x n)) :
    ArcEstimates W φ L B H f x p E false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        ArcEstimates W φ L B H f x p E true := by
  obtain ⟨c,hc,hw⟩ := FinalRow.tail hp hx hl ha hu ζ₀.pos ζ₀.bound
  obtain ⟨C,D,A,_,hd,ha',h₁,h₂⟩ := price_all hm hx hl
    ((hp.safe_all hl ha).mono (fun _ hn => hn.1)) hw ζ₀.bound hc p
  obtain ⟨h,h'⟩ := hs.sparse hp hm hx hl ha ht h₀ hH hE h₂
  exact ⟨h.bounds hx hc h₀ hd ha' h₁,fun A κ γ hk hg hw =>
    (h' A κ γ hk hg hw).bounds hx hc h₀ hd ha' h₁⟩

end Critical.Shield.Alarm.Selection
