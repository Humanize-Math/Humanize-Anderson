import PaperAlignment.CommonShiftProbe
import PaperAlignment.CommonAnchorKernels

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}


variable {v : Contact Ξ β} (p : Reference v)

def anchored (p : Reference v) (hσ : 0 < σ) (hu : σ ≤ 1) (w : Ξ) (u : Pair) :=
  ((v.S^3:ℝ):ℂ)*⟪leg p.heat hσ hu v.positive u.1,
    (p.R w - p.heat.shortGreen v.s) (leg p.heat hσ hu v.positive u.2)⟫_ℂ

theorem anchored_meas (u : Pair) :
    Measurable (fun w => anchored p hσ hu w u) := by
  simp only [anchored,ContinuousLinearMap.sub_apply]
  exact measurable_const.mul ((innerSL ℂ _).measurable.comp
    ((continuous_id.sub continuous_const).measurable.comp
      (p.measurable.apply_continuousLinearMap _)))

theorem anchored_copy (f : Bool → Ξ) (b : Bool) (u : Pair) :
    anchorEntry (duplicate p f) hσ hu (tip b) u =
      anchored p hσ hu (f b) u := by
  have he : (duplicate p f).R (tip b) = p.R (f b) :=
    ((duplicate p f).inverse (tip b)).unique (p.inverse (f b))
  rw [anchorEntry,he]
  rfl

variable (q' : Reference y)

theorem match_anchored (ha : y.a = v.a) (ht : y.s = v.s)
    {ω : Space Ω} {z : Ξ} (he : y.b.A ω = v.b.A z) (u : Pair) :
    anchorEntry q' hσ hu ω u = anchored (match_anchor q' v ha) hσ hu z u := by
  have hh : q'.R ω = (match_anchor q' v ha).R z := by
    have hj := q'.inverse ω
    rw [Reference.operator,he,ht] at hj
    exact hj.unique ((match_anchor q' v ha).inverse z)
  have he' : y.S = v.S := by rw [Contact.S,Contact.S,ht]
  have hl (x : UnitTorus) : leg q'.heat hσ hu y.positive x = leg (match_anchor q' v ha).heat hσ hu v.positive x := by
    have h' (s v' : ℝ) (hs : 0 < s) (hv : 0 < v') (he : s = v') :
        leg q'.heat hσ hu hs x = leg (match_anchor q' v ha).heat hσ hu hv x := by
      subst v'; rfl
    exact h' _ _ _ _ he'
  rw [anchorEntry,hh]
  change ((y.S^3:ℝ):ℂ)*⟪leg q'.heat hσ hu y.positive u.1,
    ((match_anchor q' v ha).R z - q'.heat.shortGreen y.s) (leg q'.heat hσ hu y.positive u.2)⟫_ℂ = _
  rw [anchored,hl,hl,ht,he']
  rfl

end Comparison
end Critical.Shield.Reset
