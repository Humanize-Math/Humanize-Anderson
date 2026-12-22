import PaperAlignment.CommonSegmentLaw
import Critical.FastCurveCosts

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open ProbabilityTheory Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace NNReal
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "I" => Grid 4
variable {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {f : X → S} {g : Y → S}
  {μ : Measure X} {ν : Measure Y}
  {N M D W ξ t r : ℝ} {a m : Coordinates.Kinetic}

attribute [local instance] Critical.fourier_separable

variable {b : ℝ → Modes.Sample X} {c : ℝ → Modes.Sample Y} {d : ℝ → Modes.Sample S}

/-- Matching the Hamiltonian on the entire parameter curve also matches the
derivative selected by the observable, including its exceptional set. -/
def TapeCurve (f : X → S) (b : ℝ → Modes.Sample X) (d : ℝ → Modes.Sample S) : Prop :=
  ∀ r x, (d r).A (f x) = (b r).A x

namespace TapeCurve
variable (h : TapeCurve f b d)
include h

theorem inverse (u : ℝ) (x : X) (t : ℝ) (a : Coordinates.Kinetic) :
    reaction (d u) t a (f x) = reaction (b u) t a x := by rw [reaction,reaction,h u x]

theorem mark (r : ℝ) (x : X) (t : ℝ) (a : Coordinates.Kinetic) :
    pulse d t a r (f x) = pulse b t a r x := by
  classical
  simp only [pulse,Tight.jet,indicator_apply,Tight.points,mem_setOf_eq,h.inverse]

theorem secure (hf : Function.Surjective f) (hg : Secure (b r) t a M) :
    Secure (d r) t a M := by
  refine ⟨hg.positive,hg.small,hg.amount,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := hf z
  rw [h r x]
  exact hg.gap x

theorem segment (hf : Function.Surjective f) (hg : SegmentSafe (b r) t a m M) :
    SegmentSafe (d r) t a m M := fun _ hs => h.secure hf (hg _ hs)

theorem estimates (hf : Function.Surjective f) {L : ℝ≥0}
    (hl : Tight.Estimates (fun u => reaction (b u) t a) L)
    (hg : ∀ u ∈ Icc (0:ℝ) 1, Secure (b u) t a M) :
    Tight.Estimates (fun u => reaction (d u) t a) L := by
  refine ⟨fun u hu => (h.secure hf (hg u hu)).measurable,?_,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := hf z
    simp only [h.inverse]
    exact hl.lip x
  · intro u hu z
    exact (h.secure hf (hg u hu)).symmetric z
  intro u hu z
  obtain ⟨x,rfl⟩ := hf z
  simp only [h.inverse]
  exact hl.compact u hu x

theorem marked (hf : Function.Surjective f) {J C : ℝ}
    (hb : Regular b t a M J C) (hr : r ∈ Ioo (0:ℝ) 1) :
    Mark (pulse d t a r) := by
  obtain ⟨L,hL⟩ := hb.estimates
  exact (h.estimates hf hL (fun u hu => (hb.safe u hu).origin)).mark hr

theorem cumulants (k : TapeCurve g c d)
    (law : IdentDistrib f g μ ν) (hs : SegmentSafe (d r) t a m M)
    (hp : Mark (pulse d t a r))
    (hc : SegmentCumulants μ D N W ξ t a m (b r) (pulse b t a r)) :
    SegmentCumulants ν D N W ξ t a m (c r) (pulse c t a r) := by
  unfold SegmentCumulants at hc ⊢
  refine shared_connected law ?_ ?_ ?_ ?_ hc
  · intro u hu i
    exact ⟨_,(hs.ordinaryMom i).meas u hu,fun x => by simp only [ordinary,h.inverse],
      fun y => by simp only [ordinary,k.inverse]⟩
  · intro u hu i
    exact ⟨_,(hs.tangentMom hp i).meas u hu,fun x => by
      simp only [tangentEntry,moved,h.inverse,h.mark], fun y => by
      simp only [tangentEntry,moved,k.inverse,k.mark]⟩
  · intro u hu i
    exact ⟨_,(hs.energyMom i).meas u hu,fun x => by simp only [segmentEnergy,vector,h.inverse],
      fun y => by simp only [segmentEnergy,vector,k.inverse]⟩
  intro u hu i
  exact ⟨_,(hs.markedEnergyMom hp i).meas u hu,fun x => by
    simp only [segmentMarkedEnergy,markedVector,vector,moved,h.inverse,h.mark], fun y => by
    simp only [segmentMarkedEnergy,markedVector,vector,moved,k.inverse,k.mark]⟩

end TapeCurve
#print axioms TapeCurve.cumulants
end Critical.LinearFlow.Meter
