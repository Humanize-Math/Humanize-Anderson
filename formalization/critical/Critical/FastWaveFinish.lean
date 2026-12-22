import Critical.FastWaveMove

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastWaveFinishSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastWaveFinishOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {b : ℝ → Modes.Sample Ω} {U : ℝ → Coordinates.Kinetic} {r : ℝ}

/-- The residual is the quadratic response minus the actual zero-order
potential. Neither endpoint test differentiates a random eigenbasis. -/
structure EndTests (μ : Measure Ω) (b : ℝ → Modes.Sample Ω) (t : ℝ)
    (U : ℝ → Coordinates.Kinetic) (r : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (W N D A H : ℝ) : Prop where
  positive : 0 ≤ A
  small : t ≤ 1
  model : N*primary μ (b r) t a ∈ Icc (1/D) D
  near : ‖a‖+A ≤ radius
  kinetic : 2048*‖U r-a‖ ≤ A
  mean : ∀ i j, |cosine (Meter.mean μ (residual (b r) t (U r) a)) i j| ≤ A/4
  marked : ∀ i j, |cosine (Meter.mean μ (residualMark b t U a r)) i j| ≤ A*(W/N)/2
  connected : (∃ J : ℝ, 0 ≤ J ∧ 2*(jetPrice*‖L‖*J) ≤ A/N ∧
    JetCost μ (ordinary (b r) t a 0) (vector (b r) t a 0) (vector (b r) t a 0) t J) ∨
    |2*cov μ (ordinary (b r) t a 0) (jetEnergy (b r) t a L)| ≤ A/N
  scalar : |N*velocity μ (b r) t a L P (W/N)| ≤ H
  direction : ‖L‖ ≤ H

theorem EndTests.finish (h : EndTests μ b t U r a L P W N D A H)
    (he : ∀ᶠ u in 𝓝 r, Frame (b u) (U u) ∧ Secure (b u) t a M)
    (hs : Safe (b r) t a M) (hp : Mark P) (hx : HasDerivAt U ((W/N) • L) r)
    (hr : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    Finish μ (b r) t a L P W N D A H := by
  have hh (i j : Fin 4) : |cosine (Meter.mean μ (ordinary (b r) t a)) i j| ≤ A/2 := by
    have hu := h.mean i j
    rw [hs.origin.mean_residual he.self_of_nhds.1] at hu
    let V := Meter.mean μ (ordinary (b r) t a)
    let T := metricSymbol (U r-a)
    have hc : cosine V i j = cosine (V+T) i j - cosine T i j := by
      simp only [cosine,Pi.add_apply]
      ring
    change |cosine V i j| ≤ _
    rw [hc]
    refine ((abs_sub _ _).trans (add_le_add hu (metric_cosine _ i j))).trans ?_
    linarith only [h.kinetic]
  refine ⟨?_,⟨h.model,?_⟩,hh,?_,?_,h.scalar,h.direction⟩
  · rw [reading,raw,hs.origin.ordinary_cov]
    refine ⟨h.model,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (norm_add_le a _).trans ((add_le_add le_rfl (ten_bound _ hh)).trans h.near)
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_add_of_nonneg_right h.positive).trans h.near
  · rcases h.connected with ⟨J,hJ,hb,hc⟩|hh
    · exact (hs.origin.jet_cost h.small hJ hc L).trans hb
    exact hh
  · intro i j
    rw [← mean_mark he hs hp hx hr]
    exact h.marked i j

end Critical.LinearFlow.Meter
