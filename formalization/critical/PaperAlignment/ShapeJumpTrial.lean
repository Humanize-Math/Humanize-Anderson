import PaperAlignment.ShapeJumpWitness
import PaperAlignment.ShapeJumpGreen

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpTrialSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTrialBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

theorem shapeTrialRestarts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (hh : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {N C J : ℝ} {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned r) w N θ M) {j l e D r : ℕ} {u : ℝ} {X : TangentV} {H : ℝ},
      j < Tangent.Radii.count N A θ → w ∈ Plate β J A → w.2.1.2.1 ≤ 1 →
      Regime C N θ → d.SafeCost → ((j:ℝ) ≤ A) → 0 ≤ H →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (∀ i, j-r ≤ i → i ≤ j → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^r * H) →
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      d.SourceRows j e → r+4 ≤ D → 12+e ≤ D → historyExponent m+74 ≤ u →
      let a₁ := A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X
      d.shapeOldWindows j l (j-r) u a₁ X →
      d.shapeRestarts j l (j-r) D 15 a₁ (Real.exp ((u-15)*A)) X := by
  filter_upwards [shapeGreenResponse W φ ψ m B M,shape_coord_small (W:=W) (B:=B) φ ψ m,
    row_upper β M,annularGain_large 128,cube_price M,
    eventually_ge_atTop (2*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    shapeRetention W φ ψ m B hh] with A hs hc hp hg hc' hφ hm hret
  intro N C J F rₛ w d j l e D r u X H hj hw hw' hr hsc hlen hH hv hnear hx ha hD hD' hu a₁ hh
  have he := d.fit.positive.le.trans d.fit.low
  have hA : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [F.pos]).trans hw.1
  have hc : d.Channels := hc (r:=rₛ) d.room.self_of_nhds hA _
  have ht := d.shapeOldSelectedHistory hh (hret d hA (by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]; exact hw')) hsc hH hv
    ((balancing_norm F.pos.le hx).trans hv) hnear hu (hp d.fit) (hc' d.fit).2.1
  intro k hk hk' hk₀ x
  have hl : (k:ℝ) ≤ A := (Nat.cast_le.mpr hk').trans hlen
  have hguard := d.wide_guard hk₀.le hr hw hl hφ hm
    hD (by omega : k ≤ (j-r)+r)
  obtain ⟨hnoise,hrow⟩ := ha k hk hk' hk₀
  obtain ⟨E,hE,hf,hb⟩ := hs d hk₀.le hc hnoise hrow
  exact d.shapeGreenSelected hk₀ x (d.shortLine_crude hk₀.le (hp d.fit) hc x) hg hE hf
    (hb hguard hD' X x) (ht k hk hk' hk₀ x)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
