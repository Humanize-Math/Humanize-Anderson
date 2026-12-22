import PaperAlignment.ShapeHighPeel

/-! Uniform prefix hypotheses with a fixed cap κ and exactly the original
admissibility predicate for each physical member of the segment. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmPrefix : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
open Alarm Topology TwoLoop.Return.FinitePart Set

def SegmentPeelControl (m : Method q.setup) (L B J κ : ℝ) (rates : Contact.Rates) (e : TailRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      LowOrders a P j t g rates ∧ PeelPoints a P j t e.f e.z K e.c


def SegmentPrefixControl (m : Method q.setup) (L B J κ : ℝ) (rates : Contact.Rates) (e : TailRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      LowOrders a P j t g rates ∧ NearPoints a P j t e.f e.z K e.c

variable {W φ ψ q m} {J κ : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

theorem SegmentPeelControl.prefix (h : SegmentPeelControl W φ ψ q m L B J κ rates e) :
    ∃ e' : TailRange, SegmentPrefixControl W φ ψ q m L B J κ rates e' := by
  obtain ⟨e',K,hK,hp⟩ := shared_peel_near W q L B J e
  refine ⟨e',fun K' _ => ?_⟩
  filter_upwards [h K hK,hp] with N hn hn'
  intro t₀ ht₀ a ha he g A j hj x hx hcap hprior
  obtain ⟨ho,hh⟩ := hn ht₀ a ha he j hj x hx hcap hprior
  exact ⟨ho,hn' ha he hj hx hh K'⟩

end Critical.Shield.Method
end
