import Critical.SpatialRestartBridge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartOrderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartOrderSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartOrderBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)
variable {G : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem batch_subset (hk : k ≤ endIndex) (h : lo ≤ i) :
    d.batch hk i ⊆ d.batch hk lo :=
  fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
    h.trans (Finset.mem_filter.mp hp).2⟩

theorem response_subset {hk : k ≤ endIndex} {x : UnitTorus} (h : lo ≤ i)
    (b : d.ShortResponse hk X lo D x E G ε) :
    d.ShortResponse hk X i D x E G ε := by
  filter_upwards [b] with z hz
  intro hi
  exact ⟨(hz hi).1,(hz hi).2.mono fun _ hr e he => hr e (d.batch_subset hk h he)⟩

theorem batch_mono (hk : k ≤ endIndex) (X : TangentV) (lo D : ℕ)
    (x : UnitTorus) (E : Set (ℕ → Ω)) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo,
      d.hiddenBatch hk X i E z ≤ d.hiddenBatch hk X lo E z ∧
      ‖d.hitSum hk X i D x z‖ ≤ ‖d.hitSum hk X lo D x z‖ := by
  filter_upwards [d.term_integrable hk X,d.hits_integrable hk X D x] with z ht hh
  intro i hi
  have hb (i : ℕ) : Integrable (fun t => ∑ e ∈ d.batch hk i,
      ‖(d.motion hk X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  have hc : ‖d.batchSize hk X i z‖ ≤ ‖d.batchSize hk X lo z‖ := by
    refine le_trans ?_ (Real.le_norm_self _)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.batchSize hk X i z from
      integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    exact integral_mono (hb i) (hb lo) fun _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi) (fun _ _ _ => norm_nonneg _)
  have he : ‖E.indicator (d.batchSize hk X i) z‖ ≤ ‖E.indicator (d.batchSize hk X lo) z‖ := by
    by_cases hz : z ∈ E
    · simpa only [indicator_of_mem hz] using hc
    simp only [indicator_of_not_mem hz,le_refl]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le),?_⟩
  have hn (t : UnitTorus) (p : Links N A θ k) : 0 ≤ hits D x t p := by
    unfold hits;split <;> norm_num
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d.hitSum hk X i D x z from
    integral_nonneg fun t => Finset.sum_nonneg fun p _ => mul_nonneg (hn t p) (norm_nonneg _))]
  exact integral_mono (hh i) (hh lo) fun t =>
    Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi)
      (fun p _ _ => mul_nonneg (hn t p) (norm_nonneg _))

/-- The probability-one set is common to all earlier indices. A sample
can choose any one of them after the estimate has been proved. -/
theorem row_alternatives (hk : k < endIndex) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (b : d.ShortResponse hk.le X lo D x E G (small)) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k, ‖d.normalizedRow hk X x z‖ ≤
      ‖d.earlierSlice hk.le hi X x z‖ + d.hiddenBatch hk.le X lo E z +
      G * ‖d.hitSum hk.le X lo D x z‖ := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hv : lo ≤ i ∧ i ≤ k
  · filter_upwards [d.batch_mono hk.le X lo D x E,
      d.row_visible hk hv.2 x hu hg (d.response_subset hv.1 b)] with z hz hh
    exact fun _ _ => hh.trans (add_le_add (add_le_add le_rfl (hz i hv.1).1)
      (mul_le_mul_of_nonneg_left (hz i hv.1).2 hg))
  exact .of_forall fun _ h h' => (hv ⟨h,h'⟩).elim

end Board
end Gauge
end Critical.Shield.Method.Vary
