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

local instance commonSegmentAngularSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R σ : ℝ} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

variable {ξ β : ℝ} [IsProbabilityMeasure μ]

structure SegmentAngularBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SegmentSignedJoined μ d t a m P s (A/N) (B/N)
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ B
  second : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    Oscillation i j (shell μ (vector d t (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t A A ∨
    |cosine (mean μ (segmentEnergy d t a m s)) i j| ≤ ‖a-m‖*shellPrice A A
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t B B ∨
    |cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j| ≤ ‖a-m‖*(2*shellPrice B B)

theorem SegmentAngularBounds.bands (h : SegmentAngularBounds μ d t a m P N A B)
    (hu : t ≤ 1) (hs : SegmentSafe d t a m (t/(β/2))) (hb : 0 < β) (hn : 0 < N) :
    SegmentBandBounds μ d t a m P N (max A (lowPrice β)) B := by
  have hh : A ≤ max A (lowPrice β) := le_max_left _ _
  have ht := hs.origin.positive
  refine ⟨h.positive.trans hh,h.nonnegative,hu,?_,?_,h.lowMark,?_,h.marked⟩
  · intro s hs'
    have h₀ := div_le_div_of_nonneg_right hh hn.le
    rcases h.joined s hs' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨fun k hk => (h₁ k hk).trans (mul_le_mul_of_nonneg_left h₀
        (by positivity)),h₂⟩
    exact Or.inr ⟨h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₀ (mul_nonneg jetPrice_nonneg (norm_nonneg _)))
      zero_le_two),h₂⟩
  · intro s hs' i j k hk
    exact (hk.mean_le hu (hs s (Ioo_subset_Icc_self hs')) hb).trans (le_max_right _ _)
  intro s hs' i j
  rcases h.second s hs' i j with ⟨h₁,h₂⟩|h₃
  · exact Or.inl ⟨fun k hk => (h₁ k hk).trans hh,fun k hk hk' =>
      (h₂ k hk hk').trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩
  exact Or.inr (h₃.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1024))
      (mul_le_mul_of_nonneg_left hh jetPrice_nonneg)) (norm_nonneg _)))

structure SegmentThinAngular (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SegmentSignedJoined μ d t a m P s (A/N) (B/N)
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ B
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t B B ∨
    |cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j| ≤ ‖a-m‖*(2*shellPrice B B)


omit [IsProbabilityMeasure μ] in
theorem SegmentThinAngular.bands (h : SegmentThinAngular μ d t a m P N A B)
    (hc : R ≤ A)
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ i j, |cosine (mean μ (segmentEnergy d t a m u)) i j| ≤ ‖a-m‖*R) :
    SegmentAngularBounds μ d t a m P N A B := by
  refine ⟨h.positive,h.nonnegative,h.joined,h.lowMark,?_,h.marked⟩
  intro s hs i j
  refine Or.inr ((he _ (Ioo_subset_Icc_self hs) i j).trans (mul_le_mul_of_nonneg_left
    (hc.trans ?_) (norm_nonneg _)))
  unfold shellPrice
  linarith only [h.positive,mul_nonneg jetPrice_nonneg h.positive]

structure SegmentPinAngular (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (N ξ σ : ℝ) : Prop where
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SegmentSignedJoined μ d t a m P s (N^ξ/N) (N^(2*ξ)*σ/N)
  tested : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Nonempty (SegmentPinTests μ d t a m P s i j (N^ξ*σ))

omit [IsProbabilityMeasure μ] in
theorem SegmentPinAngular.thin (h : SegmentPinAngular μ d t a m P N ξ σ) (hr : SegmentPinReady d t a m M (N^ξ))
    (hn : 0 < N) (hs : 0 < σ) :
    SegmentThinAngular μ d t a m P N (N^ξ) (N^(2*ξ)*σ) := by
  have he : N^ξ*(N^ξ*σ) = N^(2*ξ)*σ := by
    rw [← mul_assoc,← Real.rpow_add hn,two_mul]
  have hb (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :=
    hr.bound hs' (by positivity : 0 ≤ N^ξ*σ) (h.tested s hs' i j).some
  simp only [he] at hb
  exact ⟨by positivity,by positivity,h.joined,fun s hs i j => (hb s hs i j).1,
    fun s hs i j => Or.inr (hb s hs i j).2⟩

def SegmentPinBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (N ξ σ : ℝ) : Prop :=
  SegmentPinAngular μ d t a m P N ξ σ ∨
    ∀ s ∈ Ioo (0:ℝ) 1, ∀ {K : ℝ}, SegmentSafe d t a m K → t ≤ 1 → 1 ≤ N → 0 ≤ σ →
      Nonempty (SegmentPinMix μ d t a m P s N ξ σ)

theorem SegmentPinBounds.thin (h : SegmentPinBounds μ d t a m P N ξ σ) (hr : SegmentPinReady d t a m M (N^ξ))
    (hn : 1 ≤ N) (hs : 0 < σ) (hp : Mark P) (hξ : 0 < ξ) :
    SegmentThinAngular μ d t a m P N (N^ξ) (N^(2*ξ)*σ) := by
  refine SegmentPinAngular.thin ?_ hr (zero_lt_one.trans_le hn) hs
  rcases h with h|h
  · exact h
  exact ⟨fun s hu => Or.inr ((h s hu hr.safe hr.small hn hs.le).some.charges hr.safe hp (Ioo_subset_Icc_self hu)
      hn hξ hs.le),
    fun s hu => (h s hu hr.safe hr.small hn hs.le).some.tests hr.safe hp (Ioo_subset_Icc_self hu)⟩

#print axioms SegmentPinBounds.thin

end Critical.LinearFlow.Meter
