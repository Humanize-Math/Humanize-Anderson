import Critical.TangentColumnSparse

/-! Impact of a later mask on every earlier Green column. The bound is
uniform over the starting frequency and over the ratio of the two radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseColumnDropInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem column_drop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j)
      {σ : ℝ}, 0 < σ → 2*Real.pi*σ ≤ 1 → (h.contact hj hy).S = σ^2 →
      ∀ {l : ℕ}, l < s.grid.k → σ^2 ≤ s.grid.t (l+1) →
      ∀ {τ : ℝ}, 0 ≤ τ → h.Activation (l+1) τ → ∀ k : I, Capped ν₀ 2
        (fun z => (h.fixedField (l+1) z - h.fixedField l z)
          ((h.contact hj hy).G z (e₀ k))) (C*Real.sqrt (9^4*τ)) := by
  obtain ⟨C,hC,hc⟩ := green_profile (Ω := ℕ → Ω) q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost) 0
  have hm := q.setup.nonneg
  refine ⟨q.setup.M*C,by positivity,?_⟩
  intro A w s h j hj y hy σ hs hπ ht l hl hle τ hτ ha k
  let a := h.contact hj hy
  let X (z : ℕ → Ω) := a.G z (e₀ k)
  have hu : σ ≤ 1 :=
    (show σ ≤ 2*Real.pi*σ from le_mul_of_one_le_left hs.le
      (by linarith only [Real.two_le_pi])).trans hπ
  obtain ⟨b⟩ := Seed.cover hs
  choose E h₁ h₂ h₃ using fun i : Fin b.n =>
    h.sparse_jump hl ha hτ (b.center i)
  have hx (z) (i : Fin b.n) : ‖slice b i (X z)‖ ≤ C*σ^2*σ^2 := by
    exact (hc hs hπ h.cube a rfl ht z (h.prior_prepared hj hy hs ht z)).slice_le hs b i k
  have hp := portion_estimate b E h₁ h₂ hs hu (by positivity) X (by positivity) hx
  have hb : 0 ≤ Shot.priceAt s l := div_nonneg hm (s.grid.pos _).le
  refine (hp.weighted hb ?_).mono ?_
  · filter_upwards with z
    let T := s.update l (h.mask l z)
    have hT : ‖T‖ ≤ Shot.priceAt s l := by
      refine (Shot.update_norm s l (h.mask l z) zero_le_one fun x => ?_).trans (mul_one _).le
      exact ((h.mask l z).norm_coe_le_norm x).trans (h.jump_mask_norm l z)
    rw [h.jump_value]
    have he : T (X z) = T (∑ i, (E i).indicator (fun z => slice b i (X z)) z) := by
      conv_lhs => rw [← slice_sum b (X z)]
      rw [map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : z ∈ E i
      · rw [indicator_of_mem hi]
      rw [indicator_of_not_mem hi,map_zero]
      have hv : σ ≤ Real.sqrt (s.grid.t (l+1)) :=
        Real.le_sqrt_of_sq_le hle
      exact (insert_support s l _ ((slice_inside b i (X z)).mono hv)).2 (h₃ i z hi)
    rw [show s.update l (h.mask l z) _ = _ from he]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  · have hh := s.grid.pos (l+1)
    have hf : Shot.priceAt s l * σ^2 ≤ q.setup.M := by
      unfold Shot.priceAt
      exact (mul_le_mul_of_nonneg_left hle (div_nonneg hm hh.le)).trans_eq
        (div_mul_cancel₀ _ hh.ne')
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf hC) (Real.sqrt_nonneg _))
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary
