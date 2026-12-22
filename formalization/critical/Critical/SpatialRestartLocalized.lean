import Critical.SpatialRestartLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartLocalizedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartLocalizedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartLocalizedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)
local notation "ε₀" => Real.exp (-16*A)

variable {G : ℝ}

/-- The noise change is local up to a single integrable error. The latter is
small without requiring any smoothness of the discarded event. -/
theorem row_visible (hk : k < endIndex) (hi : i ≤ k) (x : UnitTorus)
    (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (b : d.ShortResponse hk.le X i D x E G (small)) :
    ∀ᵐ z ∂ν₀, ‖d.normalizedRow hk X x z‖ ≤
      ‖d.earlierSlice hk.le hi X x z‖ + d.hiddenBatch hk.le X i E z +
      G * ‖d.hitSum hk.le X i D x z‖ := by
  filter_upwards [d.row_ceiling_full (X:=X) hk hi x hu,
    d.batch_price hk hi x hg (Real.exp_pos _).le b] with z hz ht
  unfold hiddenBatch
  by_cases he : z ∈ E
  · rw [indicator_of_mem he]
    exact hz.trans ((add_le_add le_rfl (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))).trans
        (le_add_of_nonneg_right (mul_nonneg hg (norm_nonneg _))))
  rw [indicator_of_not_mem he,norm_zero,mul_zero,add_zero]
  exact ht he

theorem row_localized (hk : k < endIndex) (hi : i ≤ k) (hl : lo ≤ i)
    (x : UnitTorus) (hu : ∀ z, ‖d.shortLine hk.le x z‖ ≤ (crude)) (hg : 0 ≤ G)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A)))
    (b : d.ShortResponse hk.le X i D x E G (small))
    (h : Allowance W (R₀) 128 (d.earlierSlice hk.le hi X x)
      a₁ a₂ (ε₀) ((ε₀)/2)) :
    d.LocalMotion hk.le X l lo D 16 a₁ a₂ G (d.normalizedRow hk X x) := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.hiddenBatch hk.le X i E z
  refine ⟨U,_,?_,⟨d.hit_list hk.le X hl D x⟩,?_⟩
  · have hb := hQ.norm.add (d.hiddenBatch_bound hk.le X i hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  filter_upwards [d.row_visible hk hi x hu hg b,hh] with z hz hz'
  exact hz.trans (add_le_add ((add_le_add hz' le_rfl).trans (Real.le_norm_self _)) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
