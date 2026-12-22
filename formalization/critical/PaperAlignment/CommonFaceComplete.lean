import PaperAlignment.CommonFaceCoordinates
import PaperAlignment.CommonFaceDecay

/-! Joint estimates for the three coordinates at a common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing

open Comparison ProbabilityTheory
variable {R : ℝ} {x' : Trajectory.Body}
local notation "onePos" => (zero_lt_one : (0:ℝ) < 1)
local notation "oneMax" => (le_rfl : (1:ℝ) ≤ 1)


open TwoLoop.Return


/-- Both strip choices are independent, including at a common integer boundary.
The scaled mass permits different references. All other comparisons use the same
measurement matrix. Both tail estimates hold at any cutoff n². -/
theorem paper_common_radius (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
      ∀ {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1),
        ∃ E R C γ L c C' γ' L' c' : ℝ,
          0 ≤ E ∧ 0 ≤ R ∧ 0 ≤ C ∧ 0 < γ ∧ 0 ≤ L ∧ 0 < c ∧
          0 ≤ C' ∧ 0 < γ' ∧ 0 ≤ L' ∧ 0 < c' ∧
          ∀ᶠ M in atTop,
            AcrossAnchors W φ m m' B A J η M ∧
            AnchorKernels W φ m m' B J A η hσ hu M ∧
            CoordinatePairs W φ m m' B J A η E R M ∧
            StripDecay W φ m B hσ hu C γ L c M ∧
            StripDecay W φ m' B hσ hu C' γ' L' c' M := by
  filter_upwards [paper_anchor_across W φ hb,paper_anchor_kernels W φ hb,
    paper_face_coordinates W φ hb,paper_strip_decay (β := β) W φ] with B he hk hf ht
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' σ hσ hu
  obtain ⟨E,R,hE,hR,hF⟩ := hf q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη'
  obtain ⟨C,γ,L,c,hC,hγ,hL,hc,h⟩ := ht q m d.profiles hd hσ hu
  obtain ⟨C',γ',L',c',hC',hγ',hL',hc',h'⟩ := ht q' m' d'.profiles hd' hσ hu
  exact ⟨E,R,C,γ,L,c,C',γ',L',c',hE,hR,hC,hγ,hL,hc,hC',hγ',hL',hc',
    (he q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη').and
      ((hk q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη' hσ hu).and (hF.and (h.and h')))⟩

#print axioms paper_common_radius

end Critical.Shield.Reset
