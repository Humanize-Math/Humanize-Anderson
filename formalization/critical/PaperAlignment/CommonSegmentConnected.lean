import PaperAlignment.CommonSegmentEnvelope

/-! Connected-moment representation for translated observations, including
the two distinct constant-mode factors in the mixed derivative. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a m : Kinetic}

open PAM4D TwoLoop.Return.Difference
local notation "I" => Grid 4
variable {V X T Y : ℝ → I → Ω → ℝ}

variable {Q U : ℝ → I → Ω → ℝ} {K : ℝ → I → ℝ}

structure SegmentConnected (μ : Measure Ω) (D N W ξ : ℝ) (a m : Kinetic)
    (K : ℝ → I → ℝ) (V T Q U : ℝ → I → Ω → ℝ) : Prop where
  fixed : raw μ N m (V 1) ∈ box D
  near : raw μ N a (V 0) ∈ box D
  covariance : ∀ s ∈ Ioo (0:ℝ) 1, |2*cov μ (Q s 0) (V s 0)| ≤ firstCost D N ξ (a-m) / N
  kinetic : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    |cosine (mean μ (remainder (a-m) K V Q s)) i j| ≤ firstCost D N ξ (a-m) / 2
  projected : |2*cov μ (V 0 0) (T 0 0)| ≤ baseCost D N ξ W / N
  initial : ∀ i j, |cosine (mean μ (T 0)) i j| ≤ baseCost D N ξ W / 2
  mixed : ∀ s ∈ Ioo (0:ℝ) 1,
    |2*cov μ (U s 0) (V s 0) + 2*cov μ (Q s 0) (T s 0)| ≤ mixedCost D N ξ W (a-m) / N
  difference : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    |cosine (mean μ (remainder (a-m) K T U s)) i j| ≤ mixedCost D N ξ W (a-m) / 2

theorem SegmentConnected.charges (h : SegmentConnected μ D N W ξ a m K V T Q U)
    (d : Segment V (reference (a-m) K V Q) T (remainder (a-m) K T U)) :
    Translated μ D N W ξ a m V (reference (a-m) K V Q) T (remainder (a-m) K T U) := by
  refine ⟨h.fixed,h.near,?_,?_,h.projected,h.initial,?_,h.difference⟩
  · intro s hs
    rw [first_zero,cov_swap,cov_neg,mul_neg,abs_neg]
    exact h.covariance s hs
  · intro s hs
    have hc := cancels_mean (μ := μ) (a := a-m) (f := remainder (a-m) K V Q s)
      (fun j => (d.metric j).int (Ioo_subset_Icc_self hs))
    unfold reference
    rw [hc]
    exact ten_bound _ (h.kinetic s hs)
  intro s hs
  rw [first_zero,mixed_zero,cov_neg,cov_neg]
  rw [mul_neg,mul_neg,← neg_add,abs_neg]
  exact h.mixed s hs

open FixedMass Readout
open scoped FixedMass
local notation "Op" => UnitTorusOperator
variable {d : Modes.Sample Ω} {P : Ω → Op} {M : ℝ}

def SegmentCumulants (μ : Measure Ω) (D N W ξ t : ℝ) (a m : Kinetic) (d : Modes.Sample Ω)
    (P : Ω → Op) : Prop :=
  SegmentConnected μ D N W ξ a m (segmentFree t a m) (fun s => ordinary d t (segmentAt a m s))
    (fun s => tangentEntry d t a P (segmentAt a m s)) (segmentEnergy d t a m) (segmentMarkedEnergy d t a m P)

theorem SegmentCumulants.translated (h : SegmentCumulants μ D N W ξ t a m d P)
    (hs : SegmentSafe d t a m M) (hp : Mark P) :
    ∃ X Y, Nonempty (Segment (fun s => ordinary d t (segmentAt a m s)) X
      (fun s => tangentEntry d t a P (segmentAt a m s)) Y) ∧
      Translated μ D N W ξ a m (fun s => ordinary d t (segmentAt a m s)) X
        (fun s => tangentEntry d t a P (segmentAt a m s)) Y :=
  ⟨_,_,⟨hs.measurements hp⟩,SegmentConnected.charges h (hs.measurements hp)⟩

theorem SegmentCumulants.change (h : SegmentCumulants μ D N W ξ t a m d P)
    (hs : SegmentSafe d t a m M) (hp : Mark P) (hn : 0 < N) :
    Change D N W ξ (a-m) (reading μ N t d m) (reading μ N t d a)
      (measuredShift μ N t a d P m) (measuredShift μ N t a d P a) := by
  let g := hs.measurements hp
  have he := (SegmentConnected.charges h g).change hn g
  simp only [segmentAt_zero,segmentAt_one] at he
  exact he

theorem SegmentSafe.connected_derivative (hs : SegmentSafe d t a m M) (hp : Mark P)
    (h : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => Moment.drift μ (ordinary d t (segmentAt a m u) 0)
          (tangentEntry d t a P (segmentAt a m u) 0))
      (-2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) -
        2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)) s :=
  Meter.connected_derivative (hs.measurements hp) h

#print axioms SegmentCumulants.translated
#print axioms SegmentSafe.connected_derivative

end Critical.LinearFlow.Meter
