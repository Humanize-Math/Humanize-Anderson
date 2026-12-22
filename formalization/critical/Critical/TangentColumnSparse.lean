import Critical.TangentFlowJumpSparse
import Critical.TangentFlowJumpWave
import Critical.TangentFlowPulseRounded
import Critical.SeedPacking

/-! A localized resolvent column can meet only a small fraction of the
support of a later insertion. The estimate is independent of the plane frequency. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseColumnSparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Outer.Block
local notation "e₀" => torusOperatorMode 1
variable {σ t τ : ℝ}


private theorem slice_orthogonal (b : Seed.Cover σ) (v : H)
    {i j : Fin b.n} (hne : j ≠ i) :
    ⟪slice b i v,slice b j v⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [slice_ae b i v,slice_ae b j v] with x hi hj
  rw [hi,hj]
  by_cases hx : b.label x = i
  · simp [hx,Ne.symm hne]
  · simp [hx]

private theorem portion_norm (b : Seed.Cover σ) (v : H) (E : Finset (Fin b.n)) :
    ‖∑ i ∈ E, slice b i v‖^2 = ∑ i ∈ E, ‖slice b i v‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have he (f : H) : (↑(‖f‖^2):ℂ) = ⟪f,f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  simp_rw [he]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  exact fun _ _ hne => slice_orthogonal b v hne

theorem portion_estimate (b : Seed.Cover σ)
    (E : Fin b.n → Set (ℕ → Ω)) (hE : ∀ i, MeasurableSet (E i))
    (hμ : ∀ i, (ν₀).real (E i) ≤ τ) (hσ : 0 < σ) (hu : σ ≤ 1) (ht : 0 ≤ τ)
    (X : (ℕ → Ω) → H)
    (hC : 0 ≤ C) (hx : ∀ z i, ‖slice b i (X z)‖ ≤ C*σ^2) :
    Capped (ν₀) 2 (fun z => ∑ i, (E i).indicator (fun z => slice b i (X z)) z)
      (C*Real.sqrt τ) := by
  classical
  let G (z : ℕ → Ω) := ∑ i, (E i).indicator (fun _ => (C*σ^2)^2) z
  have hm : Measurable G := Finset.measurable_sum _ fun i _ =>
    measurable_const.indicator (hE i)
  have hp (z) : 0 ≤ G z := Finset.sum_nonneg fun i _ =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hi (i) : Integrable ((E i).indicator (fun _ => (C*σ^2)^2)) (ν₀) :=
    (integrable_const _).indicator (hE i)
  have hv : Integrable G (ν₀) := integrable_finset_sum _ (fun i _ => hi i)
  have he : (∫ z, G z ∂ν₀) ≤ (C*Real.sqrt τ)^2 := by
    unfold G
    rw [integral_finset_sum _ (fun i _ => hi i),mul_pow C (Real.sqrt τ),Real.sq_sqrt ht]
    refine (Finset.sum_le_sum (g:=fun _ => τ*(C*σ^2)^2) (fun i _ => ?_)).trans ?_
    · rw [integral_indicator (hE i),setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_trans (le_of_eq (show (b.n:ℝ)*(τ*(C*σ^2)^2) = ((b.n:ℝ)*σ^4)*(C^2*τ) by ring))
        (mul_le_of_le_one_left (by positivity) (b.number hσ hu))
  have hg (z) : ‖Real.sqrt (G z)‖^(2:ℕ) = G z := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp z)]
  refine ⟨fun z => Real.sqrt (G z),Bound.of_moment (by decide) (by positivity)
    hm.sqrt.aestronglyMeasurable (by simp_rw [hg]; exact hv) (by simp_rw [hg]; exact he),?_⟩
  filter_upwards with z
  apply Real.le_sqrt_of_sq_le
  unfold G
  simp only [Set.indicator]
  rw [← Finset.sum_filter,← Finset.sum_filter,portion_norm]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx z i) 2

end Room
end Gauge
end Critical.Shield.Method.Vary
