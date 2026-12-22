import Critical.TransitArcLegWave
import Critical.TransitArcMeanCosine

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanPinSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable [IsProbabilityMeasure μ] {Z : Fin b.n → Ω → ℝ}


variable {V S : Op} {c : ℝ}


variable {σ : ℝ}


structure MeanLow (t : ℝ) (i j : Fin 4) (U : Op) (A : ℝ) : Prop where
  near : ∀ k, Switched i j k → |entry (mode k) U| ≤ 4*A
  cosine : |Meter.cosine (fun k => entry (mode k) U) i j| ≤ 9*t*A

theorem ThreeValues.mean_low (h : ThreeValues V (direction i j) t c)
    (ht : 0 < t) (hs : Symmetric V)
    (hl : ∀ k, Switched i j k → ‖(V*U*V) (mode k)‖ ≤ A)
    (hp : Pinned (modShift (direction i j)) (V*U*V) (mode (-direction i j)) (Real.sqrt t) A) :
    MeanLow t i j U A := by
  have ha := (norm_nonneg _).trans hp.zero
  have he (k : I) (hk : Switched i j k) : |Meter.entry (mode k) U| ≤ 4*A := by
    apply h.entry hs hk
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact hl k hk
  refine ⟨he,?_⟩
  have hc : 0 ≤ c := by linarith only [h.lower]
  have hu : 0 ≤ 1-c*c := by nlinarith only [h.upper,h.lower]
  have hd : 1-c*c ≤ 2*t := by nlinarith only [h.loss,sq_nonneg (1-c)]
  refine (shape_two_sides (A:=8*t*A) ?_ ?_ hp.cosine_bound).trans ?_
  · rw [Meter.entry,Meter.entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← hs,h.zero]
  · intro l hh
    have hh' : Meter.entry (mode l) (V*U*V) = c*(c*Meter.entry (mode l) U) := by
      rw [Meter.entry,Meter.entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ← hs,h.near hh,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
        Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    rw [hh',← mul_assoc,← one_sub_mul,abs_mul,abs_of_nonneg hu]
    exact (mul_le_mul hd (he l hh) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Real.sq_sqrt ht.le]
  linarith only [mul_nonneg ht.le ha]

theorem mean_wave (ht : 0 < t) (hu : t ≤ 1) (hκ : 0 < κ)
    (hw : ∀ l, 1 ≤ W l) (hσ : 0 ≤ σ)
    (hl : CellDecay b (stripHeat flatLeg t*U*stripHeat flatLeg t) κ σ W)
    (hd : ∀ k, Switched i j k → weightedNorm b W (mode k) ≤ A) :
    MeanLow t i j U (σ*shellFactor κ*A) := by
  have hp (k) (hk : Switched i j k) := hl.pin (direction i j) hσ hw
    (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hκ (direction_bound i j)
    (mode k) (hd k hk)
  exact (flat_three ht hu (direction_bound i j)).mean_low ht (strip_symmetric flatLeg t)
    (fun k hk => (hp k hk).zero) (hp _ (Or.inr rfl))

end Critical.LinearFlow.Meter
