import Critical.TransitArcLegPair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegJointSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open RealAxis


variable {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)
variable {Y : Fin b.n → Fin b.n → Ω → ℝ} {a₀ : HeatSymbol}

open Shield.Alarm


theorem PairDecay.enlarge {F G : Fin b.n → Fin b.n → ℝ}
    (h : PairDecay b R κ C F) (hc : 0 ≤ C) (he : ∀ i j, F i j ≤ G i j) :
    PairDecay b R κ C G := by
  intro i j u v hu hv
  exact (h i j hu hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he i j) hc)
      (Real.exp_pos _).le) (norm_nonneg _)) (norm_nonneg _))

variable {X : Fin b.n → Fin b.n → Ω → ℝ} {Q : Ω → Op} {K : ℝ}

theorem joint_rows (ht : 0 < t) (hu : t ≤ 1) (hk : 0 < κ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ K)
    (hx : ∀ i j, Energy ν (X i j) K) (hy : ∀ i j, Energy ν (Y i j) K)
    (hl : ∀ᵐ z ∂μ₀, PairDecay b (P z) (2*κ) A (fun i j => X i j z))
    (hg : ∀ᵐ z ∂μ₀, PairDecay b (Q z) (2*κ) B (fun i j => Y i j z)) :
    ∃ Z : Fin b.n → Ω → ℝ,
      (∀ i, Energy ν (Z i) (1+packing κ*(K+K))) ∧ (∀ z i, 1 ≤ Z i z) ∧
      (∀ᵐ z ∂μ₀, CellDecay b (P z) κ A (fun i => Z i z)) ∧
      (∀ᵐ z ∂μ₀, CellDecay b (Q z) κ B (fun i => Z i z)) := by
  let V := fun i j z => X i j z + Y i j z
  have he (i j) : Energy ν (V i j) (K+K) := (hx i j).add (hy i j)
  refine ⟨decayRow b κ V,decayRow.energy ht hu hk (by positivity) he,
    fun z i => decayRow.le he κ i z,?_,?_⟩
  · filter_upwards [hl] with z hz
    exact PairDecay.row he ha (hz.enlarge ha fun i j => le_add_of_nonneg_right ((hy i j).nn z))
  filter_upwards [hg] with z hz
  exact PairDecay.row he hb (hz.enlarge hb fun i j => le_add_of_nonneg_left ((hx i j).nn z))

end Critical.LinearFlow.Meter
