import PaperAlignment.FormArcReadout
import PaperAlignment.FormArcSmall

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSampleSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ArcSample (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ)
    (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (zero : Bool) : Prop :=
  ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B))
      (X : ℕ → Set (Space Ω)) (b : ThermalChoice W φ v H p X) (a : b.Spatial)
      (z : ℕ → ℕ → Ω) (ι : ℕ → ℕ) (s : Ratio),
    StrictMono ρ ∧ StrictMono (ρ ∘ ι) ∧
    (∀ n, (b.records (a.ξ n)).p = (f (ρ n)).a ∧
      (b.records (a.ξ n)).j = (f (ρ n)).j ∧ (b.records (a.ξ n)).site.z = (f (ρ n)).center) ∧
    (∀ n, z (a.ξ (ι n)) ∈ E (ρ (ι n))) ∧ (zero = true → s.profile b = 0) ∧
    ∃ hx, Nonempty (ArcOutput b a z ι s (x ∘ ρ) hx)

theorem SourceRealization.arc {x : ℕ → ℝ} (h : SourceRealization W φ L B H f p E zero)
    (hx : Along f x) : ArcSample W φ L B H f x p E zero := by
  obtain ⟨τ,v,_,hv,X,b,a,z,hb,hm,he,hu⟩ := h.outputs
  let ρ := τ ∘ b.σ ∘ b.selected.ρ ∘ a.ξ
  have hw (n) : (b.records (a.ξ n)).p = (f (ρ n)).a ∧
      (b.records (a.ξ n)).j = (f (ρ n)).j ∧ (b.records (a.ξ n)).site.z = (f (ρ n)).center :=
    hv (b.σ (b.selected.ρ (a.ξ n)))
  have ht (n) : (x ∘ ρ) n ∈ (b.records (a.ξ n)).p.r.arc ((b.records (a.ξ n)).j+1) := by
    rw [(hw n).1,(hw n).2.1]
    exact hx (ρ n)
  obtain ⟨ι,s,hi,hs,hh,⟨hc⟩⟩ := hu.extract_arc (x ∘ ρ) ht
  exact ⟨ρ,v,X,b,a,z,ι,s,hm,hm.comp hi,hw,fun n => he (ι n),
    fun h₀ => s.profile_zero (hb h₀),ht,⟨⟨hi,hs,hu,hh,hc⟩⟩⟩

def ArcFrames (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ), Along f x →
    Tendsto (fun n => (f n).a.i.length) atTop atTop →
    (∀ᶠ n in atTop, (f n).admitted W φ L B J rates) →
    Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, SourcePrice P f p E →
      ArcSample W φ L B H f x p E false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        ArcSample W φ L B H f x p E true

theorem SourceFrames.arcs (hs : SourceFrames W φ m L B H rates) : ArcFrames W φ m L B H rates := by
  intro J f x h hl ha ht p h₀ hH E hE
  obtain ⟨hu,hv⟩ := hs.at_radius h hl ha ht h₀ hH hE
  exact ⟨hu.arc h,fun A κ γ hk hg hw => (hv A κ γ hk hg hw).arc h⟩

end Critical.Shield.Alarm.Selection
