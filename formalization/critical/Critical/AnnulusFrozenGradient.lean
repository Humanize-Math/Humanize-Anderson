import Critical.AnnulusFrozenMiss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



local instance annulusFrozenGradientSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenGradientBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)


/-- Only the operator norm of the actual noise gradient on the good
samples remains. The support statement does not require this bound. -/
def LocalGradient (k : ℕ) (hl : l < s.grid.k) (hp : RateProbes s K)
    (D : ℕ) (E : Set (ℕ → Ω)) :=
  ∀ x, ∀ᵐ z ∂Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k)), z ∉ E →
    ‖d.sensorLine hl hp z x‖ ≤ A^D

theorem missed_rate (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < s.grid.k) (hp : RateProbes s K) (hL : l < level s N θ k)
    (hg : d.GuardRadii hk i l D) (x : UnitTorus) {p : Links N A θ k}
    (ht : p ∈ d.batch hk i) :
    ∀ᵐ z ∂μ₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t p = 0 →
      d.sensorLine hl hp z x ((d.motion hk X).perturb.term t p z) = 0 := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    have h' : (0:ℕ) < ⌊A⌋₊ := by exact_mod_cast s.rolling_good.2.1.1
    exact_mod_cast Nat.succ_le_of_lt h'
  have he := (s.scheduled d.fit d.small hk).bound
  filter_upwards [ae_restrict_mem ((h₀).frozenSafe_meas he),
    ae_restrict_of_ae ((h₀).vector_support (π₀) hl hn),
    ae_restrict_of_ae (d.missed_spots hk X hg x ht)] with z hz hv hs
  have ht := (h₀).frozenSafe_good hz
  have hu : (h₀).frozenGood l z := ⟨ht.1,fun j hj => ht.2 j (hj.trans hL)⟩
  exact hs.mono fun t ht he => hv hu _ x (ht he)

theorem each_gradient (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < s.grid.k) (hp : RateProbes s K) (hL : l < level s N θ k)
    (hg : d.GuardRadii hk (pause s N θ k i) l D)
    (hh : d.LocalGradient k hl hp D E) : d.EachRate hk X hl hp i D E := by
  intro x
  let S := d.batch hk (pause s N θ k i)
  have ht := (ae_ball_iff S.countable_toSet).mpr
    (fun p hat => d.missed_rate hk X hl hp hL hg x hat)
  filter_upwards [hh x,ht] with z hz hu
  intro he
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hu] with t hs
  intro p h₁
  dsimp only
  by_cases hb : dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1
  · rw [hits,if_pos hb,one_mul]
    exact ((d.sensorLine hl hp z x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hz he) (norm_nonneg _))
  · have hm : hits D x t p = 0 := if_neg hb
    rw [hs p h₁ hm,hm,norm_zero,zero_mul,mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
