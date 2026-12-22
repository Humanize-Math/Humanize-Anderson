import PaperAlignment.ShapeSolveLink
import Critical.AnnulusHeatWalk

/-! A coarse history bound for the discarded events. Both original mollifiers enter explicitly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 205000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}


open Tangent.Even
open scoped ENNReal



local notation "ν" => (Measure.restrict ν₀ (h.safe (k₀)))
variable (U : (ℕ → Ω) → Op)

def fedRow (σ : ℝ) (X : Bloc) (z : ℕ → Ω) :=
  sandwich (c₀) z (directionAt σ w.2.1.2.1 X).2.1 (inputJet h σ X (k₀) z + U z)

include hw in
theorem fedRow_mem (hU : MemLp U 128 ν) (σ : ℝ) (X : Bloc) :
    MemLp (fedRow p h U σ X) 128 ν := by
  have hh := (F.pinned r₀).potential_meas (k₀) w
  rw [funext (h.potential (k₀))] at hh
  have hv := finite_velocity h hw (arcDirectionAt σ w.2.1.2.1 X) X.1 rfl p.bound
    (by decide : (128:ℕ) ≠ 0)
  rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hv
  exact Shot.sandwich_mem (c₀) hh (fun z => h.bounded p.bound (restore W z)) (hv.add hU)
    (directionAt σ w.2.1.2.1 X).2.1

/-- The scan uses the opposite sign because the physical insertion is D+U. -/
def fedReading (σ r ℓ : ℝ) (X : Bloc) (u : UnitTorus) (z : ℕ → Ω) : ℝ :=
  p.cubeIntegral h r ℓ ((∫ b, fedRow p h U σ X b ∂ν₀) - fedRow p h U σ X z) u

include hw in
theorem fed_row (hU : MemLp U 128 ν)
    {E : Set (ℕ → Ω)} (he : MeasurableSet E) (hs : E ⊆ h.safe (k₀))
    (σ r ℓ : ℝ) (X : Bloc) (c : ℝ) :
    ∃ b : Shot.Row Ω A, ∀ᵐ z ∂ν₀, ∀ u,
      b.read u z = E.indicator (fun t => Shot.trim A (fedReading p h U σ r ℓ X u t / c)) z := by
  have hm := (fedRow_mem p h hw U hU σ X).1
  let T (z) := (∫ t, fedRow p h U σ X t ∂ν₀) - hm.mk _ z
  have ht : StronglyMeasurable T := stronglyMeasurable_const.sub hm.stronglyMeasurable_mk
  let U' (u) (z) := E.indicator (fun t => Shot.trim A (p.cubeIntegral h r ℓ (T t) u / c)) z
  have hf : Measurable (Function.uncurry U') := by
    have hu := (p.cubeIntegral_measured h ht r ℓ).div_const c
    exact (measurable_const.max (measurable_const.min hu)).indicator (he.preimage measurable_snd)
  have hb (u z) : |U' u z| ≤ Real.exp (10*A) := by
    by_cases hz : z ∈ E
    · simp only [U',Set.indicator_of_mem hz]
      exact Shot.trim_le _ _
    simp only [U',Set.indicator_of_not_mem hz,abs_zero]
    exact (Real.exp_pos _).le
  refine ⟨⟨U',hf,hb⟩,?_⟩
  have hh := (ae_restrict_iff' (h.safe_meas p.bound)).mp hm.ae_eq_mk
  filter_upwards [hh] with z hz
  intro u
  by_cases h₁ : z ∈ E
  · simp only [U',h₁,Set.indicator_of_mem,T,← hz (hs h₁),fedReading]
  · simp only [U',Set.indicator_of_not_mem h₁]

end ShapeGauges
end Critical.Shield.Method.Vary
