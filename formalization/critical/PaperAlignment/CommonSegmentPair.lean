import Critical.TransitArcLegTests
import PaperAlignment.CommonSegmentPinMix
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentPairSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

variable {G : Ω → Op} {X Y : Ω → ℝ}

def segmentPinPair (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) (k : I) (z : Ω) :=
  let R := reaction d t (segmentAt a m s) z
  let T := segmentConnector t a m s
  entry (mode k) (G z*T*R+R*T*G z)

theorem segment_pin_pair_identity (g : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1) (k : I)
    (hg : Symmetric (G z)) :
    segmentPinColumn d t a m s G z k =
      (refSum t (segmentAt a m s) k)^2*segmentPinPair d t a m s G k z -
      2*refSum t (segmentAt a m s) k*segmentVelocity t a m s k*entry (mode k) (G z) := by
  have ht := g.origin.positive
  have ha := g.origin.small
  have hm := g.endPoint.small
  have hc := segment_connector_symmetric ht ha hm hs
  have hh := crossed_eq (p:=refSum t (segmentAt a m s) k) ((g _ hs).symmetric z) hg hc
    (segment_connector_mode ht ha hm hs k)
  rw [quadratic_swap hc,← two_mul] at hh
  unfold segmentPinPair
  simp only [entry,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re] at hh ⊢
  exact hh

theorem segment_pin_null (g : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : ∀ᵐ z ∂μ, Symmetric (G z))
    (hl : ∀ k, CenteredTest μ (fun z => entry (mode k) (G z)))
    (hp : ∀ k, CenteredTest μ (segmentPinPair d t a m s G k)) :
    SegmentPinNull μ d t a m s G := by
  constructor
  · intro k
    exact (hl k).scale ((refSum t (segmentAt a m s) k)^2)
  intro k
  refine (((hp k).scale ((refSum t (segmentAt a m s) k)^2)).diff ((hl k).scale
    (2*refSum t (segmentAt a m s) k*segmentVelocity t a m s k))).replace ?_
  exact hg.mono fun z hz => (segment_pin_pair_identity g hs k hz).symm

theorem segment_pin_velocity_zero (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) :
    segmentVelocity t a m s 0 = 0 := by
  simp [segmentVelocity,corrSlope,symbol_zero]

theorem segment_pin_energy_zero (g : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1) (z : Ω) :
    let R := reaction d t (segmentAt a m s) z
    let T := segmentConnector t a m s
    segmentEnergy d t a m s 0 z = (refSum t (segmentAt a m s) 0)^2*entry (mode 0) (R*T*R) := by
  have ht := g.origin.positive
  have ha := g.origin.small
  have hm := g.endPoint.small
  have hh := quadratic_eq (p:=refSum t (segmentAt a m s) 0) ((g _ hs).symmetric z)
    (segment_connector_symmetric ht ha hm hs) (segment_connector_mode ht ha hm hs 0)
    ((torusOperatorMode_orthonormal 1).norm_eq_one 0)
  rw [segment_pin_velocity_zero,mul_zero,zero_mul,sub_zero,add_zero] at hh
  exact hh

theorem segment_pin_column_zero (g : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : Symmetric (G z)) :
    segmentPinColumn d t a m s G z 0 = (refSum t (segmentAt a m s) 0)^2*segmentPinPair d t a m s G 0 z := by
  rw [segment_pin_pair_identity g hs 0 hg,segment_pin_velocity_zero,mul_zero,zero_mul,sub_zero]

theorem segment_pin_damped (ht : 0 < t) (hu : 0 ≤ A) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : ∀ k, Switched i j k → |entry (mode k) U| ≤ t*A)
    (h : Pinned (modShift (direction i j)) (segmentConnector t a m s*U)
      (mode (-direction i j)) (Real.sqrt t) (14000000*‖a-m‖*A))
    (hk : ∀ k, Switched i j k → ‖(segmentConnector t a m s*U) (mode k)‖ ≤ 14000000*‖a-m‖*A) :
    SegmentPinMeasured t a m s i j U A := by
  let C := 14000000*‖a-m‖/t
  have hc : 0 ≤ C := by unfold C; positivity
  have he := pin_scalar_smooth (modShift (direction i j)) hc (Real.sqrt_nonneg t)
  refine ⟨hl,((C:ℂ) • (1:Op)),?_⟩
  rcases hc.eq_or_lt with hz|hh
  · have h₀ : segmentConnector t a m s = 0 := norm_le_zero_iff.mp
      ((segment_connector_smooth ht ha hm hs (direction_bound i j)).zero.trans hz.ge)
    exact ⟨0,by rw [h₀,zero_mul,mul_zero],he,by
      constructor
      · constructor <;> simp [double,bracket] <;> positivity
      · intro k _
        simp only [ContinuousLinearMap.zero_apply,norm_zero]
        positivity⟩
  rw [show 14000000*‖a-m‖*A = C*(t*A) by unfold C; field_simp; ring] at h hk
  refine ⟨_,?_,he,pin_normalize hh h hk⟩
  rw [smul_mul_assoc,one_mul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hh.ne',
    Complex.ofReal_one,one_smul]

end Critical.LinearFlow.Meter
