import PaperAlignment.CommonSegmentWave
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentTestsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def segmentPinColumn (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (s : ℝ) (Q : Ω → Op) (z : Ω) :=
  segmentPinMixed t a m s (reaction d t (segmentAt a m s) z) (Q z)

def segmentPinContrast (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (s : ℝ) (Q : Ω → Op) (i j : Fin 4) (z : Ω) :=
  cosine (segmentPinColumn d t a m s Q z) i j

def segmentPinEntry (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op) (k : I) (z : Ω) :=
  pinLow t (segmentAt a m s) (Q z) k

/-- Only the two indicated expectations need be invariant under a change of tangent.
This allows an unbounded Gaussian correction. -/
structure SegmentPinTests (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (s : ℝ) (i j : Fin 4) (B : ℝ) where
  Q : Ω → Op
  D : Ω → ℝ
  integrable : Integrable D μ
  paid : (∫ z, D z ∂μ) ≤ B
  wave : ∀ᵐ z ∂μ, SegmentPinMeasured t a m s i j (Q z) (D z)
  low : ∀ k, Switched i j k →
    (∫ z, segmentPinEntry t a m s Q k z ∂μ) = mean μ (tangentEntry d t a P (segmentAt a m s)) k
  mixed : (∫ z, segmentPinContrast d t a m s Q i j z ∂μ) = cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j

theorem SegmentPinTests.low_bound (h : SegmentPinTests μ d t a m P s i j B) (ht : 0 < t)
    (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (hk : Switched i j k) :
    t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ 65536*B := by
  have hx (u : ℝ) : t*|u| = |t*u| := by rw [abs_mul,abs_of_pos ht]
  rw [← h.low k hk,hx,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul 65536) ?_).trans ?_
  swap
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.paid (by norm_num)
  filter_upwards [h.wave] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  exact hz.low ht hu (segment_norm ha hm hs) hk

theorem SegmentPinTests.mixed_bound (h : SegmentPinTests μ d t a m P s i j B) (hs : s ∈ Icc (0:ℝ) 1)
    (g : SegmentSafe d t a m M) (hu : t ≤ 1) (hc : 0 ≤ C)
    (hr : ∀ z, SmoothAt (modShift (direction i j)) (reaction d t (segmentAt a m s) z)
      (Real.sqrt t) (C*t)) :
    |cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j| ≤ 2*(‖a-m‖*pinPrice C*B) := by
  rw [← h.mixed,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.integrable.const_mul (2*(‖a-m‖*pinPrice C))) ?_).trans ?_
  swap
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.paid
      (by unfold pinPrice; positivity)) zero_le_two
  filter_upwards [h.wave] with z hz
  rw [Real.norm_eq_abs,mul_assoc]
  exact hz.mixed g.origin.positive hu g.origin.small g.endPoint.small hs ((g _ hs).symmetric _) (hr z)

structure SegmentPinReady (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic) (M A : ℝ) : Prop where
  safe : SegmentSafe d t a m M
  small : t ≤ 1
  large : 65536 ≤ A
  smooth : ∃ C : ℝ, 0 ≤ C ∧ pinPrice C ≤ A ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ i j z,
      SmoothAt (modShift (direction i j)) (reaction d t (segmentAt a m s) z)
        (Real.sqrt t) (C*t)

theorem SegmentPinReady.increase (h : SegmentPinReady d t a m M A) (hh : A ≤ B) :
    SegmentPinReady d t a m M B := by
  obtain ⟨C,hC,hc,h₀⟩ := h.smooth
  exact ⟨h.safe,h.small,h.large.trans hh,C,hC,hc.trans hh,h₀⟩

theorem SegmentPinReady.bound (h : SegmentPinReady d t a m M A) (hs : s ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hf : SegmentPinTests μ d t a m P s i j B) :
    (∀ k, Switched i j k → t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ A*B) ∧
    |cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j| ≤ ‖a-m‖*(2*shellPrice (A*B) (A*B)) := by
  obtain ⟨C,hC,hc,h₀⟩ := h.smooth
  have hh := Ioo_subset_Icc_self hs
  have ha := h.safe.origin.small
  refine ⟨fun _ hk => (hf.low_bound h.safe.origin.positive h.small ha h.safe.endPoint.small hh hk).trans
    (mul_le_mul_of_nonneg_right h.large hB),?_⟩
  refine (hf.mixed_bound hh h.safe h.small hC (h₀ _ hh _ _)).trans ?_
  rw [mul_assoc ‖a-m‖,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hab : 0 ≤ A*B := mul_nonneg (by linarith only [h.large]) hB
  unfold shellPrice
  linarith only [hab,mul_nonneg jetPrice_nonneg hab,mul_le_mul_of_nonneg_right hc hB]

open Shield.Alarm Shield.Alarm.Mass Seed TwoLoop.Return Modes Stay

theorem segment_pin_ready (g : SegmentSafe d t a m M) (hu : t ≤ 1) (hc : 0 ≤ C) (hk : 0 < κ)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, Rapid (reaction d t (segmentAt a m s) z) (Real.sqrt t) C κ) :
    SegmentPinReady d t a m M (max 65536 (pinPrice (C*Real.exp (8*κ)*shellFactor κ))) := by
  have ht := g.origin.positive
  refine ⟨g,hu,le_max_left _ _,_,?_,le_max_right _ _,?_⟩
  · have hs : 0 ≤ shellFactor κ := by
      have h₀ := packing_nonneg κ
      have h₁ := packing_nonneg (κ/2)
      have h₂ := packing_nonneg (κ/2/2)
      unfold shellFactor
      positivity
    positivity
  intro s hs i j z
  have hr := rapid_modulation _ (fun {_ _} hf => hh s hs z hf) hc
    (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hk (direction_bound i j)
  rwa [Real.sq_sqrt ht.le] at hr

end Critical.LinearFlow.Meter
