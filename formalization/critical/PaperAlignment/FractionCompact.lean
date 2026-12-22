import PaperAlignment.FractionSelection
import PaperAlignment.CommonClosedStripVariation

/-! Compact choice with an arbitrary finite collection of readings,
including relative endpoints. The drift is stated at the frozen anchor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionCompactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (DirectionTest)

namespace FieldSpeed
variable {θ g d : ℝ} {v y : State} {D₀ : DirectionTest}


open Trajectory (StripPoint Sensors LocalRay NearLip physicalSpeed toPaper fromPaper)
variable {ι : Type} {F : ι → StripPoint → ℝ} {D₁ : Set StripPoint} {V : ℝ}


open scoped ContDiff ENNReal
open Trajectory (toPaper_fromPaper fromPaper_smooth closed_strip_variation)

def PaperBounds (N C θ : ℝ) (p : StripPoint) (y : State) : Prop :=
  let q := p.2.1.2.1
  |y.2.1 + Gauge.leading p.2.2*q^2| ≤ (Tangent.cost C+37)*q^2*N^(-1/200:ℝ) ∧
  ‖kinetic y‖ ≤ (184*(1+C)+1)*q*N^(-1/200:ℝ) ∧
  (Tangent.Radii.radius N N θ 0)^2*|y.1| ≤ 2*N

theorem physical_bounds {p : StripPoint} (_hN : 0 < N) (hg : 0 < p.2.1.2.1)
    (hd : |Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1| ≤ 36*N^(-1/200:ℝ))
    (hv : Bounds N C (fromPaper p).2.1.2.1 (Gauge.leading (fromPaper p).2.1)
      (Tangent.Radii.radius N N θ 0) v) :
    PaperBounds N C θ p (physicalSpeed (fromPaper p).2.1.2.1 v) := by
  obtain ⟨hu,hk,hm⟩ := hv
  have ha : (fromPaper p).2.1.2.1^2 = p.2.1.2.1 := Real.sq_sqrt hg.le
  rw [ha] at hu hk
  let q := p.2.1.2.1
  let g := (fromPaper p).2.1.2.1
  refine ⟨?_,?_,?_⟩
  · have hh : |(Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1)*q^2| ≤
        36*N^(-1/200:ℝ)*q^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg q)]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    change |-2*g*v.2.1 + Gauge.leading p.2.2*q^2| ≤ (Tangent.cost C+37)*q^2*N^(-1/200:ℝ)
    rw [show -2*g*v.2.1 + Gauge.leading p.2.2*q^2 =
      -(2*g*v.2.1-Gauge.leading (fromPaper p).2.1*q^2) +
      (Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1)*q^2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hu hh).trans_eq (by unfold q;ring)
  · change ‖-kinetic v‖ ≤ _
    rwa [norm_neg]
  change _*|-v.1| ≤ _
  rw [abs_neg,mul_comm]
  exact hm

def CompactField (F : ι → StripPoint → ℝ) (D : Set StripPoint) (N C θ V : ℝ) : Prop :=
  ∃ w : StripPoint → State, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
    (∀ j : ℕ, ∃ B : ℝ, ∀ p, ‖iteratedFDeriv ℝ j w p‖ ≤ B) ∧
    (∀ p, ‖kinetic (w p)‖ ≤ kineticLimit N C) ∧
    (∀ p ∈ D, PaperBounds N C θ p (w p)) ∧
    (∀ i, ∀ p ∈ D, Filter.limsup (fun u : ℝ =>
      dist (F i (fromPaper (p + u • direction (w p)))) (F i (fromPaper p)) / |u|)
      (𝓝[≠] 0) ≤ 2*V) ∧
    ∀ i, ∀ {a b : ℝ} (γ : ℝ → StripPoint), ContinuousOn γ (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt γ (direction (w (γ t))) t) →
      (∀ t ∈ Icc a b, γ t ∈ D) →
      eVariationOn (F i ∘ (fromPaper ∘ γ)) (Icc a b) ≤ ENNReal.ofReal (2*V*(b-a))

theorem compact_field [Finite ι] (hN : 0 < N) (hC : 0 ≤ C) (hV : 0 < V)
    (hD : IsCompact D₁)
    (hg : ∀ p ∈ D₁, 0 < p.2.1.2.1)
    (hd : ∀ p ∈ D₁, |Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1| ≤ 36*N^(-1/200:ℝ))
    (hp : ∀ p ∈ D₁, DirectionAt F N C θ V (fromPaper p)) :
    CompactField F D₁ N C θ V := by
  let D := fromPaper '' D₁
  have hc : IsCompact D := hD.image_of_continuousOn
    (fun p h => (fromPaper_smooth (hg p h)).continuousAt.continuousWithinAt)
  have he : toPaper '' D = D₁ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      rwa [toPaper_fromPaper (hg p hp)]
    exact fun p h => ⟨_,⟨p,h,rfl⟩,toPaper_fromPaper (hg p h)⟩
  have ht : ∀ w ∈ D, DirectionAt F N C θ V w := by
    rintro _ ⟨p,h,rfl⟩
    exact hp p h
  obtain ⟨w,hs,hk,hu,hv,hw,hl,hr⟩ := (family F N C θ V).field hc
    (fun _ h => (ht _ h).1) (by unfold kineticLimit; positivity) (family_choice hN hC hV ht)
  have hnear (i : ι) (p : StripPoint) (h : p ∈ D₁) : NearLip (F i) (fromPaper p) := by
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := hp p h
    exact (hh i).1
  refine ⟨w,hs,hk,hu,hv,?_,?_,?_⟩
  · intro p h
    obtain ⟨v,hv,hw⟩ := hw _ (show fromPaper p ∈ D from ⟨p,h,rfl⟩)
    rw [toPaper_fromPaper (hg p h)] at hw
    rw [hw]
    exact physical_bounds hN (hg p h) (hd p h) hv.1
  · intro i p h
    exact hl i p (he.ge h) (mem_univ _) (hnear i p h)
  intro i a b γ hγ hder hmem
  apply closed_strip_variation (by positivity)
  · intro _ t ht
    exact ((hnear i _ (hmem t ht)).continuousAt.comp
      (fromPaper_smooth (hg _ (hmem t ht))).continuousAt).comp_continuousWithinAt (hγ t ht)
  intro r s har hsb _
  have hx (t : ℝ) (h : t ∈ Icc r s) : t ∈ Ioo a b := ⟨har.trans_le h.1,h.2.trans_lt hsb⟩
  refine hr i (show 0 ≤ 2*V by positivity) γ (fun _ h => hder _ (hx _ h))
    (fun _ h => hnear i _ (hmem _ (Ioo_subset_Icc_self (hx _ h)))) ?_
  intro t h
  change γ t ∈ toPaper '' (D ∩ Set.univ)
  rw [inter_univ,he]
  exact hmem _ (Ioo_subset_Icc_self (hx _ h))

#print axioms compact_field
end FieldSpeed
end Critical.Shield.Method.Vary
