import PaperAlignment.CommonFaceUniform
import PaperAlignment.CommonFaceMoments
import PaperAlignment.CommonAnchorComplete

/-! Joint estimates for the three coordinates at a common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FaceCoordinates (P : ProbabilityMeasure Ω) (U : Reference y) (V : Reference z)
    (M D R : ℝ) : Prop :=
  |faceVariance P U - faceVariance P V| ≤ D ∧
  (∀ i j, |faceKinetic P U i j - faceKinetic P V i j| ≤ D) ∧
  ∀ δ K : ℝ, 0 < δ → 0 < K →
    δ ≤ Real.sqrt (faceKinetic P U).det → 0 ≤ (faceKinetic P V).det →
    1/(K*M) ≤ faceVariance P U → 1/(K*M) ≤ faceVariance P V →
    |faceClock P U - faceClock P V| ≤
      ((96*R^3*D/δ)*(K*M)+10*R^2*D*(K*M)^2)/d₀

def CoordinatePairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup)
    (B J A η E R M : ℝ) : Prop :=
  ∀ {x x' : Trajectory.Body} {a : Course (Space Ω) m} {b : Course (Space Ω) m'}
      {t : ℝ} {i j : ℕ} {y z : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Trajectory.Body.Safe β J M x' → x.2 = x'.2 →
    StripChoice W φ m B M x a → StripChoice W φ m' B M x' b →
    Face a t i → Face b t j → t ≤ -β*M → t ≤ -(η*M)/2 →
    StrictPrefix a P i t A → StrictPrefix b P j t A →
    Solution a i t y → Solution b j t z →
    ∀ (U : Reference y) (V : Reference z), U.G = V.G →
      FaceCoordinates P U V M (facePrice E η (Real.exp t) M |x.1-x'.1|) R

theorem paper_face_coordinates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hb : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
      ∀ A J η : ℝ, β ≤ η → η ≤ 1 →
        ∃ E R : ℝ, 0 ≤ E ∧ 0 ≤ R ∧
          ∀ᶠ M in atTop, CoordinatePairs W φ m m' B J A η E R M := by
  filter_upwards [paper_face_moments W φ hb] with B he
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη'
  obtain ⟨E,hE,h⟩ := he q q' m m' d hh hd hδ d' hh' hd' hδ' A J η hη hη'
  obtain ⟨R,hR,hs⟩ := face_size P q.beta onePos oneMax
  refine ⟨E,R,hE,hR,?_⟩
  filter_upwards [h,hs,eventually_gt_atTop (0:ℝ)] with M h hs hm
  intro x x' a b t i j y z hx hx' he ha hb hi hj ht ht' hc hc' hy hz U V hH
  obtain ⟨hv,hg⟩ := h hx hx' he ha hb hi hj ht ht' hc hc' hy hz U V hH
  refine ⟨hv,hg,?_⟩
  intro δ K hδ hK hl hr hv₁ hv₂
  exact root_ratio (mul_pos hK hm) hv₁ hv₂ hδ (hs ha hx hi hy ht U) (hs hb hx' hj hz ht V)
    hg hl hr hv

end Critical.Shield.Reset
