import PaperAlignment.CommonSegmentScreen

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

attribute [local instance] Critical.fourier_separable
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

local instance commonSegmentProbeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Uniform invertibility along the actual translated segment. -/
def SegmentSafe (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic) (M : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, Secure d t (segmentAt a m s) M

theorem SegmentSafe.origin (h : SegmentSafe d t a m M) : Secure d t a M := by
  simpa only [segmentAt_zero] using h 0 (left_mem_Icc.mpr zero_le_one)

theorem SegmentSafe.endPoint (h : SegmentSafe d t a m M) : Secure d t m M := by
  simpa only [segmentAt_one] using h 1 (right_mem_Icc.mpr zero_le_one)

theorem SegmentSafe.along (h : SegmentSafe d t a m M) (z : Ω) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 s, IsDomainInverse (addBounded (d.A z) (screen t (segmentAt a m u)))
      (reaction d t (segmentAt a m u) z) :=
  (show ∀ᶠ u in 𝓝 s, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hs.1 hs.2).mono
    fun u hu => ((h u hu).solve z).1

def segmentEnergy (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (k : I) (z : Ω) :=
  quadratic (segmentConnector t a m s) (vector d t (segmentAt a m s) k z) (vector d t (segmentAt a m s) k z)

def segmentMarkedEnergy (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic) (P : Ω → Op)
    (s : ℝ) (k : I) (z : Ω) :=
  quadratic (segmentConnector t a m s) (markedVector d t a P (segmentAt a m s) k z)
    (vector d t (segmentAt a m s) k z) +
  quadratic (segmentConnector t a m s) (vector d t (segmentAt a m s) k z)
    (markedVector d t a P (segmentAt a m s) k z)

def segmentFree (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (k : I) := (refSum t (segmentAt a m s) k)⁻¹

variable {P : Ω → Op}

theorem SegmentSafe.ordinary_deriv (h : SegmentSafe d t a m M) (hs : s ∈ Ioo (0:ℝ) 1) (k : I) (z : Ω) :
    HasDerivAt (fun u => ordinary d t (segmentAt a m u) k z)
      (reference (a-m) (segmentFree t a m) (fun u => ordinary d t (segmentAt a m u)) (segmentEnergy d t a m) s k z) s := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hm := h.endPoint.small
  have hv := Ioo_subset_Icc_self hs
  exact diagonal_deriv (segment_sum_deriv ht ha hm hv k) (refSum_pos ht (segment_norm ha hm hv) k).ne'
    (response_deriv (h.along z hs) (segment_screen_deriv ht ha hm hs))
    ((h s hv).symmetric z) (segment_connector_symmetric ht ha hm hv) (segment_connector_mode ht ha hm hv k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one k)

set_option maxHeartbeats 930000 in
theorem SegmentSafe.tangent_deriv (h : SegmentSafe d t a m M) (hp : Symmetric (P z))
    (hs : s ∈ Ioo (0:ℝ) 1) (k : I) :
    HasDerivAt (fun u => tangentEntry d t a P (segmentAt a m u) k z)
      (remainder (a-m) (segmentFree t a m) (fun u => tangentEntry d t a P (segmentAt a m u))
        (segmentMarkedEnergy d t a m P) s k z) s := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hm := h.endPoint.small
  have hv := Ioo_subset_Icc_self hs
  unfold remainder segmentMarkedEnergy markedVector vector tangentEntry segmentFree
  exact differential_deriv (R := fun u => reaction d t (segmentAt a m u) z)
    (P := fun u => moved d t a P (segmentAt a m u) z) (e := torusOperatorMode 1 k)
    (p := fun u => refSum t (segmentAt a m u) k) (segment_sum_deriv ht ha hm hv k) (refSum_pos ht (segment_norm ha hm hv) k).ne'
    (transport_deriv (R := fun u => reaction d t (segmentAt a m u) z)
      (L := fun u => screen t (segmentAt a m u)) (h.along z hs) (segment_screen_deriv ht ha hm hs) (screen t a) (P z))
    ((h s hv).symmetric z) (h.origin.moved_symmetric (h s hv) hp)
    (segment_connector_symmetric ht ha hm hv) (segment_connector_mode ht ha hm hv k)

end Critical.LinearFlow.Meter
