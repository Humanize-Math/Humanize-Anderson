import PaperAlignment.ShapeJumpBills
import Critical.SpatialWindowPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpWideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpWideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
variable {lo D e : ℕ}
local notation "active₀" => Room.safe (h₀) (level (F₀.pinned rₛ) N θ (j+1))
local notation "ν₁" => Measure.restrict (ν₀) (active₀)
local notation "law₁" => d.pointLaw k

variable {σ : ℝ} {S : Set (ℕ → Ω)}
theorem shapeWideCut (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ} (hS : MeasurableSet S)
    (hz : d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂(ν₀).restrict S, z ∉ E → ‖Y z‖ ≤ σ*‖Z z‖) :
    PiecesAt (F₀.pinned rₛ) l (overhead θ D + e) v (L+14) H ((S \ E).indicator Y) := by
  apply (d.shapeTerminalPrice h b hz).paid hσ (F₀.pinned rₛ).pos.le ha (hm hh hσ hs)
  filter_upwards [(ae_restrict_iff' hS).mp hy] with z h'
  by_cases hi : z ∈ S \ E
  · rw [Set.indicator_of_mem hi]
    exact h' hi.1 hi.2
  rw [Set.indicator_of_not_mem hi,norm_zero]
  exact mul_nonneg hσ (norm_nonneg _)

theorem shapeWideAhead (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hi : i < (F₀.pinned rₛ).grid.k) (hi' : i ≤ level (F₀.pinned rₛ) N θ (j+1))
    (hf : ∀ y, ∃ Z, d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖frozenEntry (F₀.pinned rₛ) i 1 (d.shapeOld h.last X hi) y z‖ ≤ σ*‖Z z‖) :
    frozenAhead (F₀.pinned rₛ) i l (overhead θ D + e) v (L+14) H 1 (ν₁) E (d.shapeOld h.last X hi) := by
  intro y
  have hS := (h₀).safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small h.last).bound
  have hT : AEStronglyMeasurable (d.shapeOld h.last X hi) (ν₁) :=
    d.shapeStamped _ X hi hi'
  let T := hT.mk (d.shapeOld h.last X hi)
  let Y := frozenEntry (F₀.pinned rₛ) i 1 T y
  have hy : Measurable Y := frozenEntry_meas hT.stronglyMeasurable_mk y
  obtain ⟨Z,hz,hy'⟩ := hf y
  refine ⟨((active₀) \ E).indicator Y,hy.indicator (hS.diff he),
    d.shapeWideCut h b hm hh hσ hs ha hS hz ?_,?_⟩
  · filter_upwards [hT.ae_eq_mk,hy'] with z hq hf
    intro hx
    dsimp only [Y,T,frozenEntry]
    rw [← hq]
    exact hf hx
  filter_upwards [hT.ae_eq_mk,ae_restrict_mem hS] with z hq hm'
  intro hx
  rw [Set.indicator_of_mem (show z ∈ (active₀) \ E from ⟨hm',hx⟩)]
  dsimp only [Y,T,frozenEntry]
  rw [← hq]


theorem shapeWideHistory (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D v)
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hl : l < level (F₀.pinned rₛ) N θ (j+1)) (hp : RateProbes (F₀.pinned rₛ) K)
    (hf : ∀ x, ∃ Z, d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖d.shapeRecent h.last X i l z x‖ ≤ σ*‖Z z‖) :
    frozenHistory (F₀.pinned rₛ) l (overhead θ D + e) v (L+14) H (ν₁) E (d.shapeRecent h.last X i l) := by
  have hS := (h₀).safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small h.last).bound
  let T := (active₀) \ E
  have hT : MeasurableSet T := hS.diff he
  obtain ⟨F,hF,hg,hb,hv⟩ := d.shapeRecentMeas (X:=X) h.last i hl hp
  let Y (z) (x) := T.indicator (fun z => F z x) z
  have hy : Measurable (Function.uncurry Y) := by
    have hu := hF.indicator (hT.preimage (show Measurable (@Prod.fst (ℕ → Ω) UnitTorus) from measurable_fst))
    simpa only [Y,Function.uncurry, Set.indicator, Set.mem_preimage] using hu
  refine ⟨Y,⟨hy,fun z x => Set.indicator_nonneg (fun _ _ => hg _ _) z,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨c,hc⟩ := hb z
    refine ⟨max c 0,fun x => ?_⟩
    by_cases hz : z ∈ T
    · exact (Set.indicator_of_mem hz _).trans_le ((hc x).trans (le_max_left _ _))
    exact (Set.indicator_of_not_mem hz _).trans_le (le_max_right _ _)
  · intro x
    obtain ⟨Z,hz,hy'⟩ := hf x
    apply d.shapeWideCut h b hm hh hσ hs ha (Y:=fun z => F z x) (E:=E) hS hz
    filter_upwards [hv,hy'] with z hq hf
    intro hx
    rw [hq]
    exact hf hx
  filter_upwards [hv,ae_restrict_mem hS] with z hq hz
  intro hx x
  dsimp only [Y]
  rw [Set.indicator_of_mem (show z ∈ T from ⟨hz,hx⟩),hq]

def shapeWidePrices (hk : k ≤ endIndex) (X : TangentV) (l f n lo D : ℕ) (σ a₁ L : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < (F₀.pinned rₛ).grid.k, A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
    (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
    (∀ y, ∃ Z, d.shapeNextCost hk X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂law₁, z ∉ E → ‖frozenEntry (F₀.pinned rₛ) i 1 (d.shapeOld hk X hi) y z‖ ≤ σ*‖Z z‖) ∧
    (∀ x, ∃ Z, d.shapeNextCost hk X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂law₁, z ∉ E → ‖d.shapeRecent hk X i l z x‖ ≤ σ*‖Z z‖)

theorem shapeWideRows (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : WideMargin A θ D (entryOrder))
    (hh : 0 ≤ H) (hσ : 0 ≤ σ) (hs : σ ≤ Real.exp ((27/2)*A)*H)
    (ha : σ*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hl : l < level (F₀.pinned rₛ) N θ (j+1)) (hp : RateProbes (F₀.pinned rₛ) K)
    (hc : d.shapeWidePrices h.last X l f n lo D σ a₁ L E) :
    d.shapeFrozenRows h.last X l f n (overhead θ D + e) (L+14) H E := by
  intro i hi hi' ht ht'
  obtain ⟨hy,hx⟩ := hc i hi hi' ht ht'
  exact ⟨d.shapeWideAhead h b hm hh hσ hs ha he hi' (hi.trans hl).le hy,
    d.shapeWideHistory h b hm hh hσ hs ha he hl hp hx⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
