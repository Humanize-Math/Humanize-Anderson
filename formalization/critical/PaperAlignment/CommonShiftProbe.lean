import PaperAlignment.CommonRecenterBound

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def revised (p : Reference v) (hσ : 0 < σ) (hu : σ ≤ 1) (w : Ξ) (u : Pair) :=
  ((v.S^3:ℝ):ℂ)*⟪leg v.a hσ hu v.positive u.1,
    (p.R w - v.a.shortGreen v.s) (leg v.a hσ hu v.positive u.2)⟫_ℂ

theorem revised_meas (u : Pair) :
    Measurable (fun w => revised p hσ hu w u) := by
  simp only [revised,ContinuousLinearMap.sub_apply]
  exact measurable_const.mul ((innerSL ℂ _).measurable.comp
    ((continuous_id.sub continuous_const).measurable.comp
      (p.measurable.apply_continuousLinearMap _)))

def duplicate (f : Bool → Ξ) : Reference (copy v f) := ⟨p.G,p.cube,p.near⟩

theorem revised_copy (f : Bool → Ξ) (b : Bool) (u : Pair) :
    paperHeatEntry (duplicate p f).changed hσ hu (tip b) u =
      revised p hσ hu (f b) u := by
  have he : (duplicate p f).R (tip b) = p.R (f b) :=
    ((duplicate p f).inverse (tip b)).unique (p.inverse (f b))
  rw [← reconstructed_eq,reconstructed,Reference.changed_G,he]
  rfl

variable (q' : Reference y)

def match_anchor (v : Contact Ξ β) (ha : y.a = v.a) : Reference v :=
  ⟨q'.G,q'.cube,by rw [←ha]; exact q'.near⟩

theorem match_revised (ha : y.a = v.a) (ht : y.s = v.s)
    {ω : Space Ω} {z : Ξ} (he : y.b.A ω = v.b.A z) (u : Pair) :
    paperHeatEntry q'.changed hσ hu ω u = revised (match_anchor q' v ha) hσ hu z u := by
  have hh : q'.R ω = (match_anchor q' v ha).R z := by
    have hj := q'.inverse ω
    rw [Reference.operator,he,ht] at hj
    exact hj.unique ((match_anchor q' v ha).inverse z)
  have he' : y.S = v.S := by rw [Contact.S,Contact.S,ht]
  have hl (x : UnitTorus) : leg y.a hσ hu y.positive x = leg v.a hσ hu v.positive x := by
    have h' (s v' : ℝ) (hs : 0 < s) (hv : 0 < v') (he : s = v') :
        leg y.a hσ hu hs x = leg v.a hσ hu hv x := by
      subst v';rw [ha]
    exact h' _ _ _ _ he'
  rw [← reconstructed_eq,reconstructed,Reference.changed_G,hh]
  change ((y.S^3:ℝ):ℂ)*⟪leg y.a hσ hu y.positive u.1,
    ((match_anchor q' v ha).R z - y.a.shortGreen y.s) (leg y.a hσ hu y.positive u.2)⟫_ℂ = _
  rw [revised,hl,hl,ha,ht,he']

end Comparison
end Critical.Shield.Reset
