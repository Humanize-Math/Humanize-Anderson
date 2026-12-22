import Critical.FastBandCost

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnWindowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

/-- A Gaussian change of velocity preserves the derivative of the covariance.
The two terms in its product rule need not be invariant separately. -/
def SignedJoined (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (s A B : ℝ) : Prop :=
  Joined μ d t a P s A B ∨
    (|2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ 2*(jetPrice*‖a‖*A) ∧
     |2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0) +
       2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0)| ≤
         6*(jetPrice*‖a‖*B))

theorem Safe.signed_joined (h : Safe d t a M) (hp : Mark P) (hu : t ≤ 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : SignedJoined μ d t a P s A B) :
    |2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ 2*(jetPrice*‖a‖*A) ∧
    |2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0) +
      2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0)| ≤
        6*(jetPrice*‖a‖*B) := by
  rcases hc with hc|hc
  · have hb := h.joined hp hu hs hA hB hc
    exact ⟨hb.1,(abs_add_le _ _).trans hb.2⟩
  exact hc

structure BandBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  high : t ≤ 1
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SignedJoined μ d t a P s (A/N) (B/N)
  low : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (ordinary d t (line a s)) k| ≤ A
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ B
  second : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    Oscillation i j (shell μ (vector d t (line a s)) (vector d t (line a s)) i j) t A A ∨
    |cosine (mean μ (energy d t a s)) i j| ≤ ‖a‖*shellPrice A A
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (line a s)) (vector d t (line a s)) i j) t B B ∨
    |cosine (mean μ (markedEnergy d t a P s)) i j| ≤ ‖a‖*(2*shellPrice B B)

def shellConstant := 6144+6*jetPrice

namespace BandBounds
variable (h : BandBounds μ d t a P N A B) (g : Safe d t a M) (p : Mark P)
  (hn : 0 < N) (ha : shellConstant*A ≤ D*N^ξ) (hb : shellConstant*B ≤ D*N^(2*ξ)*(W/N))

include h g p hn ha in
theorem covariance (hs : s ∈ Ioo (0:ℝ) 1) :
    |2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ firstCost D N ξ a/N := by
  refine (g.signed_joined p h.high (Ioo_subset_Icc_self hs) (div_nonneg h.positive hn.le)
    (div_nonneg h.nonnegative hn.le) (h.joined s hs)).1.trans ?_
  have hh : 2*jetPrice*A ≤ D*N^ξ := by
    refine le_trans ?_ ha
    unfold shellConstant
    exact mul_le_mul_of_nonneg_right (by linarith only [jetPrice_nonneg]) h.positive
  unfold firstCost
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg a)]

include h g p hn hb in
theorem mixed (hs : s ∈ Ioo (0:ℝ) 1) :
    |2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0) +
      2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0)| ≤
        mixedCost D N ξ W a/N := by
  refine (g.signed_joined p h.high (Ioo_subset_Icc_self hs) (div_nonneg h.positive hn.le)
    (div_nonneg h.nonnegative hn.le) (h.joined s hs)).2.trans ?_
  have hh : 6*jetPrice*B ≤ D*N^(2*ξ)*(W/N) := by
    refine le_trans ?_ hb
    unfold shellConstant
    exact mul_le_mul_of_nonneg_right (by linarith) h.nonnegative
  unfold mixedCost
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg a)]

include h g ha in
theorem kinetic (hs : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :
    |cosine (mean μ (remainder a (free t a) (fun u => ordinary d t (line a u))
      (energy d t a) s)) i j| ≤ firstCost D N ξ a/2 := by
  have hu := Ioo_subset_Icc_self hs
  have hc : |cosine (mean μ (energy d t a s)) i j| ≤ ‖a‖*shellPrice A A := by
    rcases h.second s hs i j with hh|hh
    · exact hh.charge g.origin.positive h.high g.origin.small hu
        h.positive h.positive (g.energy_sum μ hu i j)
    exact hh
  refine (projected_charge g.origin.positive g.origin.small hu
    (fun k => (g.ordinaryMom k).int hu) (fun k => (g.energyMom k).int hu)
    (h.low s hs i j) hc).trans ?_
  have he : 2*(1024*A+shellPrice A A) ≤ D*N^ξ := by
    refine le_trans ?_ ha
    unfold shellPrice shellConstant
    linarith only [h.positive,mul_nonneg jetPrice_nonneg h.positive]
  unfold firstCost
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg a)]

include h g p hb in
theorem difference (hs : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :
    |cosine (mean μ (remainder a (free t a) (fun u => tangentEntry d t a P (line a u))
      (markedEnergy d t a P) s)) i j| ≤ mixedCost D N ξ W a/2 := by
  have hu := Ioo_subset_Icc_self hs
  refine le_trans (b:=‖a‖*(1024*B+2*shellPrice B B)) ?_ ?_
  · rcases h.marked s hs i j with hh|hh
    · exact g.mixed_charge p h.high hu h.nonnegative h.nonnegative hh (h.lowMark s hs i j)
    exact projected_charge g.origin.positive g.origin.small hu
      (fun k => (g.tangentMom p k).int hu) (fun k => (g.markedEnergyMom p k).int hu)
      (h.lowMark s hs i j) hh
  have he : 2*(1024*B+2*shellPrice B B) ≤ D*N^(2*ξ)*(W/N) := by
    refine le_trans ?_ hb
    unfold shellPrice shellConstant
    linarith only [h.nonnegative,mul_nonneg jetPrice_nonneg h.nonnegative]
  unfold mixedCost
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg a)]

end BandBounds
end Critical.LinearFlow.Meter
