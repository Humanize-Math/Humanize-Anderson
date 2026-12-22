import PaperAlignment.ShapeJumpTickets
import Critical.AnnulusFrozenVersion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpBillsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpBillsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpBillsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
variable {lo D e : ℕ}
local notation "active₀" => Room.safe (h₀) (level (F₀.pinned rₛ) N θ (j+1))
local notation "ν₁" => Measure.restrict (ν₀) (active₀)
local notation "law₁" => d.pointLaw k

theorem shapeRecentMeas (hk : k ≤ endIndex) (i : ℕ)
    (hl : l < level (F₀.pinned rₛ) N θ k) (hp : RateProbes (F₀.pinned rₛ) K) :
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x, 0 ≤ F z x) ∧ (∀ z, ∃ b : ℝ, ∀ x, F z x ≤ b) ∧
      ∀ᵐ z ∂law₁, F z = d.shapeRecent hk X i l z := by
  let hi := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  let U z := fedValue d hk X l z - fedValue d hi X l z
  have hj := hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  have hm : AEStronglyMeasurable U (law₁) :=
    (((responseValue_mem d hk X (motionRows d X k) hj.le).1).sub
      (responseValue_mem d hi X (motionRows d X _ ) hj.le).1).mono_measure
      (Measure.restrict_mono (Shot.later_safe (h₀) hl.le) le_rfl)
  let V := hm.mk U
  refine ⟨fun z x => ‖(h₀).frozenVectorRate l z 0 (V z) x‖,
    ((h₀).frozen_vector_joint hj 0 hm.stronglyMeasurable_mk).norm,
    fun z x => norm_nonneg _, ?_, ?_⟩
  · intro z
    refine ⟨sensorCost q K * (t₀) * ‖V z‖,fun x => ?_⟩
    exact (h₀).frozen_kinetic_sensor hj z hp
      (by simp [Trajectory.Body.kinetic]) le_rfl x
  · filter_upwards [hm.ae_eq_mk] with z hz
    change U z = V z at hz
    rw [← hz]
    rfl

theorem shapePaidAhead (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hi : i < (F₀.pinned rₛ).grid.k) (hi' : i ≤ level (F₀.pinned rₛ) N θ (j+1))
    (hf : ∀ y, ∃ Z, d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖frozenEntry (F₀.pinned rₛ) i 1 (d.shapeOld h.last X hi) y z‖ ≤ (σ₀)*‖Z z‖) :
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
    d.shapePaidCut h b hm hh hs ha hS hz ?_,?_⟩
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


theorem shapePaidHistory (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hl : l < level (F₀.pinned rₛ) N θ (j+1)) (hp : RateProbes (F₀.pinned rₛ) K)
    (hf : ∀ x, ∃ Z, d.shapeNextCost h.last X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂ν₁, z ∉ E → ‖d.shapeRecent h.last X i l z x‖ ≤ (σ₀)*‖Z z‖) :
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
    apply d.shapePaidCut h b hm hh hs ha (Y:=fun z => F z x) (E:=E) hS hz
    filter_upwards [hv,hy'] with z hq hf
    intro hx
    rw [hq]
    exact hf hx
  filter_upwards [hv,ae_restrict_mem hS] with z hq hz
  intro hx x
  dsimp only [Y]
  rw [Set.indicator_of_mem (show z ∈ T from ⟨hz,hx⟩),hq]

def shapeLocalPrices (hk : k ≤ endIndex) (X : TangentV) (l f n lo D : ℕ) (a₁ L : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < (F₀.pinned rₛ).grid.k, A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
    (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
    let σ := scaling w A (r₀) X
    (∀ y, ∃ Z, d.shapeNextCost hk X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂law₁, z ∉ E → ‖frozenEntry (F₀.pinned rₛ) i 1 (d.shapeOld hk X hi) y z‖ ≤ σ*‖Z z‖) ∧
    (∀ x, ∃ Z, d.shapeNextCost hk X l lo D a₁ (Real.exp (L*A)) 15 Z ∧
      ∀ᵐ z ∂law₁, z ∉ E → ‖d.shapeRecent hk X i l z x‖ ≤ σ*‖Z z‖)

theorem shapeRowsFromRestart (h : d.shapeRegister J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.shapeRestarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hm : Margin A θ D (entryOrder))
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H) (he : MeasurableSet E)
    (hl : l < level (F₀.pinned rₛ) N θ (j+1)) (hp : RateProbes (F₀.pinned rₛ) K)
    (hc : d.shapeLocalPrices h.last X l f n lo D a₁ L E) :
    d.shapeFrozenRows h.last X l f n (overhead θ D + e) (L+14) H E := by
  intro i hi hi' ht ht'
  obtain ⟨hy,hx⟩ := hc i hi hi' ht ht'
  exact ⟨d.shapePaidAhead h b hm hh hs ha he hi' (hi.trans hl).le hy,
    d.shapePaidHistory h b hm hh hs ha he hl hp hx⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
