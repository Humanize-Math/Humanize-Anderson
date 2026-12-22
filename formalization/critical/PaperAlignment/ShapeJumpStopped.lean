import PaperAlignment.ShapeJumpInert
import PaperAlignment.ShapeJumpWide
import PaperAlignment.ShapeJumpGradient
import PaperAlignment.ShapeJumpLinks
import PaperAlignment.ShapeJumpDepth
import Critical.TangentSlotStopped

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpStoppedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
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

local instance shapeJumpStoppedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpStoppedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}


local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "τ₀" => Real.sqrt (F₀.grid.t (i+1))
local notation "window₀" => A^4*(τ₀)
local notation "size₀" => A^3*(τ₀)
open Shot.Thermal
open Alarm.OffBall.Collar

open Shot
local notation "active₀" => Room.safe (h₀) (level (F₀.pinned rₛ) N θ k)

def shapeStoppedMoment (hk : k ≤ endIndex) (X : TangentV) (l f n : ℕ) (a₁ : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < (F₀.pinned rₛ).grid.k, A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
    (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
    ∀ x, Capped ((ν₀).restrict ((active₀) \ E)) 128 (frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x) a₁

variable {χ : ℝ}
theorem shapeStoppedRows (hk : k ≤ endIndex) (hl : l < level (F₀.pinned rₛ) N θ k)
    (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A)
    (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (hf : 60 ≤ f) (hA : 32770 ≤ A)
    (hh : ∀ {i} (hi : i < (F₀.pinned rₛ).grid.k), 9*(256*(A^3*Real.sqrt ((F₀.pinned rₛ).grid.t (i+1)))) ≤ 1 →
      SlotSize ((h₀).frozenFace hi) (A^3*Real.sqrt ((F₀.pinned rₛ).grid.t (i+1))) (Real.exp A^21) ε)
    (hc : 0 ≤ c) (h₁ : Move.Full d X 256 (σ₀) c)
    (h₂ : 2*(4096*(Real.exp A^21)^11*Real.sqrt ε)*Real.exp ((c+3)*A) +
      4*Real.exp ((c+220)*A)*Real.exp (-(4*(c+64)*A)) ≤ Real.exp (-15*A))
    (hE : MeasurableSet E)
    (hr : (ν₀).real ((active₀) \ E)ᶜ ≤ Real.exp (-256*(4*(c+64)*A)))
    (hb : Real.exp ((c+220)*A) ≤ Real.exp (L*A)) (hp : RateProbes (F₀.pinned rₛ) K)
    (hpos : 0 ≤ a₁)
    (hχ : 1 ≤ strip χ A)
    {E' : Set (ℕ → Ω)} (hsub : E ⊆ E') (hg : d.UniformGradient k hp χ E')
    (h : d.shapeStoppedMoment hk X l f n (strip χ A*a₁) E)
    (htouch : ∀ i, i < l → A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
      (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
      lo ≤ pause (F₀.pinned rₛ) N θ k i ∧ d.GuardRadii hk (pause (F₀.pinned rₛ) N θ k i) l D) :
    d.shapeWidePrices hk X l f n lo D ((σ₀)*strip χ A) a₁ L E' := by
  intro i hi hi' ht ht'
  let σ := scaling w A (r₀) X
  have hk' := ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  have hQ := (h₀).safe_meas hk'
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  obtain ⟨hl',hu⟩ := htouch i hi ht ht'
  refine ⟨?_,fun x => ⟨_,d.shapeHitPrice hk X hl' hpos (Real.exp_pos _).le 15 x,?_⟩⟩
  swap
  ·
    have heq : d.pointLaw k = Measure.restrict ν₀ ((h₀).frozenSafe (level (F₀.pinned rₛ) N θ k)) := by
      erw [(h₀).frozenSafe_eq hk']
      rfl
    rw [heq]
    exact d.shapeScaledTicket hk X (hl.trans_le hk') hp hl hu hg x
  intro x
  let S := (active₀) \ E
  let Y := frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi') x
  let Z := fun z => (strip χ A)⁻¹*S.indicator Y z
  have hS : MeasurableSet S := hQ.diff hE
  have he : S ⊆ (h₀).safe i := fun _ hz => Shot.later_safe (h₀) (hi.trans hl).le hz.1
  have hV := d.shapeInertBill (a₁:=a₁) hk hi' hw nh hB hφ hm ha hf ht hA
    (hh hi' (slot_mini hA (hl.trans_le hk') hf ht)) hc h₁ h₂ hS he hr hb x hχ
    (h i hi hi' ht ht' x)
  refine ⟨Z,⟨Z,_,hV,⟨d.shapeNullList hk X lo D⟩,.of_forall fun _ => by simp⟩,?_⟩
  filter_upwards [ae_restrict_mem hQ] with z hz hnot
  have hzs : z ∈ S := ⟨hz,fun h => hnot (hsub h)⟩
  change ‖_‖ ≤ σ*strip χ A*‖Z z‖
  unfold Z
  rw [d.shapeInertScale,norm_mul,Real.norm_of_nonneg hσ.le,indicator_of_mem hzs,norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (strip_nn χ A)), ←mul_assoc, mul_assoc σ,
    mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hχ)),mul_one]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
