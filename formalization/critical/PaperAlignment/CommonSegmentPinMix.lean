import PaperAlignment.CommonSegmentNull
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentPinMixSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

variable {ξ : ℝ}

structure SegmentPinVariances (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ)
    (a m : Coordinates.Kinetic) (s : ℝ) (Q : Ω → Op) (ρ σ : ℝ) : Prop where
  plain : SpreadAt μ (ordinary d t (segmentAt a m s) 0) ρ
  balance : ∃ η : ℝ, 1 ≤ η ∧
    SpreadAt μ (segmentEnergy d t a m s 0) (‖a-m‖*(ρ/η)) ∧
    SpreadAt μ (segmentPinEntry t a m s Q 0) (σ*(η*ρ))
  cross : SpreadAt μ (fun z => segmentPinColumn d t a m s Q z 0) (‖a-m‖*(σ*ρ))

theorem SegmentPinVariances.charges (h : SegmentPinVariances μ d t a m s G ρ σ)
    (hs : 0 ≤ σ) (ha : ρ^2 ≤ A) (hb : σ*ρ^2 ≤ B) :
    |2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ 2*(jetPrice*‖a-m‖*A) ∧
    |2*segmentPinDrift μ d t a m s G| ≤ 6*(jetPrice*‖a-m‖*B) := by
  obtain ⟨η,hη,hq,hm⟩ := h.balance
  have hp := zero_lt_one.trans_le hη
  have hr := h.plain.positive
  have h₁ := (hq.covariance h.plain).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_self hr hη) (norm_nonneg _)) hr)
  have h₂ := h.plain.covariance h.cross
  have h₃ : |cov μ (segmentEnergy d t a m s 0) (segmentPinEntry t a m s G 0)| ≤ ‖a-m‖*(σ*ρ^2) := by
    refine (hq.covariance hm).trans_eq ?_
    field_simp
    ring
  have he (X : ℝ) (hx : 0 ≤ X) : ‖a-m‖*X ≤ jetPrice*‖a-m‖*X := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one_le_jetPrice
  constructor
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) zero_le_two
    rw [mul_assoc ‖a-m‖,← sq]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (he _ ((sq_nonneg _).trans ha))
  have h₄ := (mul_le_mul_of_nonneg_left hb (norm_nonneg (a-m))).trans
    (he _ ((mul_nonneg hs (sq_nonneg _)).trans hb))
  rw [segmentPinDrift,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add h₂ h₃)) zero_le_two).trans ?_
  linarith only [h₄,mul_nonneg (norm_nonneg (a-m)) (mul_nonneg hs (sq_nonneg ρ))]

/-- The same correction is used for both terms of the differentiated covariance. -/
structure SegmentPinMix (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (s N ξ σ : ℝ) where
  G : Ω → Op
  null : SegmentPinNull μ d t a m s G
  drift : segmentPinDrift μ d t a m s G = 0
  spread : SegmentPinVariances μ d t a m s (segmentPinChange d t a m P s G) (Real.sqrt (N^ξ/N)) σ
  waves : ∀ i j, ∃ D : Ω → ℝ, Integrable D μ ∧ (∫ z, D z ∂μ) ≤ N^ξ*σ ∧
    ∀ᵐ z ∂μ, SegmentPinMeasured t a m s i j (segmentPinChange d t a m P s G z) (D z)

theorem SegmentPinMix.charges (h : SegmentPinMix μ d t a m P s N ξ σ) (g : SegmentSafe d t a m M)
    (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1) (hn : 1 ≤ N) (hξ : 0 < ξ) (hu : 0 ≤ σ) :
    |2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ 2*(jetPrice*‖a-m‖*(N^ξ/N)) ∧
    |2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) +
      2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)| ≤
        6*(jetPrice*‖a-m‖*(N^(2*ξ)*σ/N)) := by
  have hn' := zero_lt_one.trans_le hn
  rw [h.null.drift g hp hs h.drift]
  refine h.spread.charges hu (Real.sq_sqrt (by positivity)).le ?_
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,mul_comm σ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hξ])) hu) hn'.le

theorem SegmentPinMix.tests (h : SegmentPinMix μ d t a m P s N ξ σ) (g : SegmentSafe d t a m M)
    (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    Nonempty (SegmentPinTests μ d t a m P s i j (N^ξ*σ)) := by
  obtain ⟨D,hi,hh,hw⟩ := h.waves i j
  exact ⟨SegmentPinTests.corrected g hp hs h.null hi hh hw⟩

end Critical.LinearFlow.Meter
