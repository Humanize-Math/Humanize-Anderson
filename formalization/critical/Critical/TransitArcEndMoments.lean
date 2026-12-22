import Critical.FastWaveFinish
import Critical.FastGrowthClosing

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance prefixArrivalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance prefixArrivalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {b : ℝ → Modes.Sample Ω} {U : ℝ → Coordinates.Kinetic} {r : ℝ}

structure EndMoments (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ)
    (U : ℝ → Coordinates.Kinetic) (r : ℝ) (a L : Coordinates.Kinetic)
    (W A N : ℝ) : Prop where
  mean : ∀ i j, |cosine (Meter.mean μ (residual (b r) t (U r) a)) i j| ≤ A/4
  marked : ∀ i j, |cosine (Meter.mean μ (residualMark b t U a r)) i j| ≤ A*(W/N)/2
  connected : (∃ J : ℝ, 0 ≤ J ∧ 2*(jetPrice*‖L‖*J) ≤ A/N ∧
    JetCost μ (ordinary (b r) t a 0) (vector (b r) t a 0) (vector (b r) t a 0) t J) ∨
    |2*cov μ (ordinary (b r) t a 0) (jetEnergy (b r) t a L)| ≤ A/N

variable {D' ξ : ℝ}

omit [IsProbabilityMeasure μ] in
theorem EndMoments.tests (h : EndMoments μ b t U r a L W A N)
    (ht : t ≤ 1) (hd : 0 < D) (hd' : D ≤ D') (hn : 0 < N)
    (h₁ : 1/D + firstCost D N ξ a ≤ N*primary μ (b r) t a)
    (h₂ : N*primary μ (b r) t a + firstCost D N ξ a ≤ D)
    (h₃ : ‖a‖+A+firstCost D N ξ a ≤ radius)
    (he : 2048*‖U r-a‖ ≤ A)
    (hv : |N*velocity μ (b r) t a L P (W/N)| ≤ H)
    (hh : ‖L‖ ≤ H) : EndTests μ b t U r a L P W N D' A H := by
  have hc : 0 ≤ firstCost D N ξ a := by unfold firstCost; positivity
  exact ⟨le_trans (by positivity) he,ht,
    ⟨(one_div_le_one_div_of_le hd hd').trans ((le_add_of_nonneg_right hc).trans h₁),
      ((le_add_of_nonneg_right hc).trans h₂).trans hd'⟩,
    (le_add_of_nonneg_right hc).trans h₃,he,h.mean,h.marked,h.connected,hv,hh⟩

namespace Trace.Growth

variable {S : Table Ω} {K ε : ℝ} {E F G : ℕ → ℝ}

theorem Account.end_velocity (h : Account S μ a L W N K R A ε E F G)
    (f : S.Intervals μ a L W N (posted S μ a L W N A E) F G) :
    |N*velocity μ (S.d S.n) (S.t S.n) a L (S.P S.n) (W/N)| ≤ cap A K := by
  have hn := h.mesh.positive
  have he : |(S.data μ a L W N).v S.n| ≤ cap A K/N :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1/N)).trans (h.uniform f le_rfl)
  rw [abs_mul,abs_of_pos hn,mul_comm]
  exact (le_div_iff₀ hn).mp he

end Trace.Growth
end Critical.LinearFlow.Meter
