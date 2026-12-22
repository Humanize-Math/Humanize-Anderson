import PaperAlignment.ShapeJumpSpecific
import PaperAlignment.ShapeJumpRetained
import Critical.TangentSlotPulseFinish

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpRotationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpRotationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpRotationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
open Cubic.Warm
theorem shapeActiveRotated (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ)
    (hh : 103 < m.H)
    (o : ℕ) (θ M c : ℝ) (hc : c ≤ frozenExponent q m.H K+16) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} (d : Board (F₀.pinned rₛ) w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified → d.PulsePrices (frozenExponent q m.H K) (offsetGain χ/8) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), w.2.1.2.1 ≤ 1 →
      ∀ x X : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.shapeRequest d₀ e.size x X j
      Move.Full d X 128 H c → Move.Full d X 256 H c →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
      ∀ {f n : ℕ} {E : Set (ℕ → Ω)}, 5 ≤ f →
      ∀ l ∈ between (F₀.pinned rₛ) N θ j, d.shapePulseShifts hj X l f n o H χ E := by
  let L := historyExponent m+16
  have hp : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  obtain ⟨D,γ,hD,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((shapePulseCostEventually q (pausePower o) hχ hγ c L D).and
      ((shape_coord_small (W:=W) (B:=B) φ ψ m).and
        ((eventual_price (4*(o+2)+3) 16).and (shapeRetention W φ ψ m B hh))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    count_length θ,
    eventually_ge_atTop (4*max φ.radius ψ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|]
    with N hN hn hlen hφ hm hd hM A C J w F₀ rₛ d hs hP j hj hsafe hcert hE
      h hg hq hw x X e d₀ H hv hv' hX hne f n E hf l hl _ i hi hi' hmin _ k hk hband p
  have he := d.before_pulse h hj hl hi hf hmin
  have hl' : A/2 ≤ -w.1 := by linarith only [hP.1,(F₀.pinned rₛ).pos]
  obtain ⟨hK,hcoord,hA,hr⟩ := h₀' A (hN.trans d.fit.low)
  have hU (z : ℕ → Ω) : ‖d.room.self_of_nhds.jointRate
      (coord ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) i z‖ ≤ Real.exp (L*A) := by
    refine ((d.room.self_of_nhds.jointRate_bound
      (coord ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)+1)) hi'.le z).trans
      (hcoord d.room.self_of_nhds hl' _ _ hi'.le)).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
  have hprev : ∀ a, k ≤ a → a < j → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D a X ≤ A^o*H := by
    intro a ha' ha''
    exact d.shapeNearbyCharge h hg hq x X hj.le (k:=a) (r:=o)
      ((Nat.sub_le_iff_le_add.mpr hband.2.1).trans ha') ha''.le
  have hℓ := ((F₀.pinned rₛ).grid.logPoint_mono (he.trans_le (d.level_le hj (Nat.le_succ j) h))).trans
    ((F₀.pinned rₛ).scheduled d.fit d.small hj).arc.1
  exact d.shapePulseSpecific hs hsafe hcert hP (hr d hl' (by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]; exact hw)) h hj hi' he hk hband
    (show 2*max φ.radius ψ.radius ≤ A by linarith only [hφ,d.fit.low,(F₀.pinned rₛ).pos]) (hm.trans d.fit.low) (hd.trans d.fit.low)
    (by linarith only [hn,d.fit.low]) (hM.trans d.fit.low)
    ((Nat.cast_le.mpr hj.le).trans (hlen d.fit)) hA p hγ hD
    (hy d.room.self_of_nhds hi'.le ((F₀.pinned rₛ).grid.arc_right i) (d.narrow hn hj hℓ))
    hv hX hne hprev hU hE hv' hp hc hK hχ E


end Board
end Gauge
end Critical.Shield.Method.Vary
end
