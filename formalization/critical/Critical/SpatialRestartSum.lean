import Critical.SpatialRestartRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartSumSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartSumBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)


/-- The nonlocal error is priced against the total norm of the actual
summands, before cancellation in the auxiliary coordinates. -/
def batchSize (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (z : ℕ → Ω) : ℝ :=
  ∫ t, ∑ e ∈ d.batch hk i, ‖(d.motion hk X).perturb.term t e z‖

variable {G : ℝ}

def ShortResponse (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) (E : Set (ℕ → Ω)) (G ε : ℝ) :=
  ∀ᵐ z ∂ν₀, z ∉ E →
    ‖d.shortLine hk x z‖ ≤ G ∧
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ e ∈ d.batch hk i, hits D x t e = 0 →
      let Y := (d.motion hk X).perturb.term t e z
      ‖d.shortLine hk x z Y‖ ≤ ε * ‖Y‖

theorem batch_price (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hg : 0 ≤ G) (he : 0 ≤ ε)
    (b : d.ShortResponse hk.le X i D x E G ε) :
    ∀ᵐ z ∂ν₀, z ∉ E → ‖d.normalizedRow hk X x z‖ ≤
      ‖d.earlierSlice hk.le hi X x z‖ + ε * ‖d.batchSize hk.le X i z‖ +
      G * ‖d.hitSum hk.le X i D x z‖ := by
  filter_upwards [d.row_split hk hi X,d.hits_integrable hk.le X D x,
    d.term_integrable hk.le X,b] with z hz ht ht' hb
  intro hu
  obtain ⟨hb,hm⟩ := hb hu
  have hh : Integrable (fun t => ∑ e ∈ d.batch hk.le i,
      ‖(d.motion hk.le X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht' e (Finset.mem_filter.mp h).1).norm)
  rw [hz x,add_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) he)
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hg))))
  rw [batchSize,hitSum,← integral_const_mul,← integral_const_mul G,
    ← integral_add (hh.const_mul ε) ((ht i).const_mul G)]
  refine norm_integral_le_of_norm_le ((hh.const_mul ε).add ((ht i).const_mul G)) ?_
  filter_upwards [hm] with t hs
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he' => ?_)
  by_cases hm : hits D x t e = 0
  · rw [hm,zero_mul,mul_zero,add_zero]
    exact hs e he' hm
  have hv : hits D x t e = 1 := by
    unfold hits at hm ⊢
    split
    · rfl
    · rename_i h; exact (hm (if_neg h)).elim
  rw [hv,one_mul]
  exact ((d.shortLine hk.le x z).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg he (norm_nonneg _))))

end Board
end Gauge
end Critical.Shield.Method.Vary
