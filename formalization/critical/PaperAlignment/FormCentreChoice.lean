import PaperAlignment.FormCentreScale
import PaperAlignment.FormCentreSupport
import PaperAlignment.FormUnitSquares

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance immutableRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


omit ζ₀ in
theorem FinalRow.Limits.subsequence {σ : ℝ} {hs : 0 < σ} {hx : Along f x}
    {ρ τ : ℕ → ℕ} {u : ℕ → ℕ → Ω} (h : FinalRow.Limits W f x hx hs ρ u) (ht : StrictMono τ) :
    FinalRow.Limits W f x hx hs (ρ ∘ τ) (u ∘ τ) := by
  obtain ⟨Y,C,hC,h⟩ := h
  exact ⟨Y,C,hC,fun l => ⟨fun i => ((h l).1 i).comp ht.tendsto_atTop,
    (h l).2.1.comp ht.tendsto_atTop,(h l).2.2⟩⟩

def SelectedArc (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ)
    (hx : Along f x) (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (zero : Bool) : Prop :=
  ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B))
      (X : ℕ → Set (Space Ω)) (b : ThermalChoice W φ v H p X) (a : b.Spatial)
      (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio),
    StrictMono ρ ∧ StrictMono (ρ ∘ ι) ∧
    (∀ n, (b.records (a.ξ n)).p = (f (ρ n)).a ∧
      (b.records (a.ξ n)).j = (f (ρ n)).j ∧ (b.records (a.ξ n)).site.z = (f (ρ n)).center) ∧
    (∀ n, z (a.ξ (ι n)) ∈ E (ρ (ι n))) ∧ (zero = true → s.profile b = 0) ∧
    ∃ h, ∃ (_o : ArcOutput b a z ι s (x ∘ ρ) h) (τ : ℕ → ℕ),
      StrictMono τ ∧ StrictMono (ρ ∘ ι ∘ τ) ∧
      let u := fun n => z (a.ξ (ι (τ n)))
      (∀ n, u n ∈ E (ρ (ι (τ n)))) ∧
      FinalRow.Limits W f x hx ζ₀.pos (ρ ∘ ι ∘ τ) u ∧
      (∃ N, Centres.Localized W f x (ρ ∘ ι ∘ τ) u (s.η b) N) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ d l : ℕ,
        (∀ i, Tendsto (fun n => Rows.row (b.records (a.ξ (ι (τ n)))) ζ₀.pos
          (restore W (u n)) d (twice l) i) atTop (𝓝 (a.cells d (twice l) i))) ∧
        Tendsto (fun n => Rows.energy (b.records (a.ξ (ι (τ n)))) ζ₀.pos d (twice l+1)
          (restore W (u n))) atTop (𝓝 (∑ i, a.cells d (twice l) i ^ 2)) ∧
        ∑ i, a.cells d (twice l) i ^ 2 ≤ Rows.growth D d l

theorem ArcEstimates.select (h : ArcEstimates W φ L B H f x p E zero) (hx : Along f x) :
    SelectedArc W φ L B H f x hx p E zero := by
  obtain ⟨Z,D,hD,hr,hs,hh,ρ,v,X,b,a,z,ι,s,hρ,hι,hr',he,hz,h,⟨o⟩⟩ := h
  let u := fun n => z (a.ξ (ι n))
  have hu : ∀ n, u n ∈ Z ((ρ ∘ ι) n) := he
  obtain ⟨τ,hτ,ht⟩ := FinalRow.limits hx hh hι hu
  obtain ⟨κ,hκ,hk⟩ := Centres.locate (ρ := (ρ ∘ ι) ∘ τ) (u := u ∘ τ) hs
    (o.support_small.comp hτ.tendsto_atTop)
    (fun d => (o.support_scale hr' d).comp hτ.tendsto_atTop) (hι.comp hτ) (fun n => hu (τ n))
  have hin (n) := hr.inside _ (he n)
  refine ⟨ρ,v,X,b,a,z,ι,s,hρ,hι,hr',hin,hz,h,o,τ ∘ κ,hτ.comp hκ,hι.comp (hτ.comp hκ),
    fun n => hin (τ (κ n)),ht.subsequence hκ,⟨_,hk⟩,?_⟩
  exact o.source.cell_limits (o.mono.comp (hτ.comp hκ))

end Critical.Shield.Alarm.Selection
