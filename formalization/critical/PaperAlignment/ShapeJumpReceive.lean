import PaperAlignment.ShapeJumpTransfer
import PaperAlignment.ShapeJumpOpening
import PaperAlignment.ShapeJumpWeights
import PaperAlignment.ShapeJumpUniform
import PaperAlignment.ShapeSweepBroad
import PaperAlignment.ShapeSolveRelaySupply
import PaperAlignment.ShapeSolveAccount
import PaperAlignment.ShapeSolveShift
import Critical.SpatialWindowPrevious

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpReceiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

local instance shapeJumpReceiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpReceiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve
theorem shapeReceiver (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (broad : Broad W φ ψ m B K) :
    ∀ᶠ R in atTop, ∀ J θ M : ℝ, ∀ {δ : ℝ}, 0 < δ → ∀ o : ℕ, ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned rₛ) (-A,x,0) A θ M) {C : ℝ},
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned rₛ).rolling A x) P (-A/100) (2*R) →
      d.SafeCost → d.Certified → x.2.1 ≤ 1 →
      ∀ (g : Regime C A θ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64) (v X : TangentV),
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ {j} (hj : j < Tangent.Radii.count A A θ),
        let H := d.shapeRequest p z.size v X j
        forward (Tangent.Radii.radius A A θ 0) x.2.1 X ≠ 0 →
        ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (13*A)*H →
        (∀ l ∈ between (F.pinned rₛ) A θ j, d.shapePrice hj X l H (historyExponent m+52)) →
        LocalBill d hj X (A^(-1/10:ℝ)*H) ∧
        ∀ l ∈ between (F.pinned rₛ) A θ j, ∀ i, ∀ hi : i ≤ j+1, j ≤ i+o →
          Guard (d.pointLaw (j+1)) (d.room.self_of_nhds.touch l)
            (d.shapePastSlope (hi.trans hj) X l) (Real.exp (δ*A)*H) := by
  filter_upwards [shapeUniform W φ ψ m hb family K broad.width broad.localized broad.spatial hT hh hδ hu]
    with R hgrad J θ M δ hδ₀ o
  have hr₀ : 0 < stripRate δ := by unfold stripRate; positivity
  filter_upwards [hgrad J hr₀,eventual_price (o+4) 15,shift_budget o (o+4) hδ₀,
    shape_account W φ ψ m B, Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (sensorCost q K)),
    power_small,shapeRetention W φ ψ m B hh,Move.full_moments W φ ψ m B hh,
    count_length θ,eventually_ge_atTop |M|, eventually_ge_atTop (2*max φ.radius ψ.radius),
    eventually_ge_atTop m.d.φ.radius,eventually_ge_atTop m.dependency,eventually_ge_atTop (8/δ:ℝ),
    eventually_ge_atTop (credit m * (16 * coefficient β))]
    with A hplate hprice hshift hacc hK hcost hret hfull hlen hM hφ hm hd hA he
      F rₛ x d C hw hy hs hc hw' g hg hq v X z p j hj H hx hv hprices
  let s := F.pinned rₛ
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have hl' : A/2 ≤ -(-A,x,(0:State)).1 := by dsimp;linarith only [F.pos]
  have hw'' : d.room.self_of_nhds.data.g ≤ 1 := by
    rw [Room.data,(values _ _ d.room.self_of_nhds.inside).2.1]; exact hw'
  have hn : ((j+1:ℕ):ℝ) ≤ A :=
    (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count A A θ from hj)).trans (hlen d.fit)
  obtain ⟨hp,T,hT₁,hT₂,hT₃⟩ := hplate d hw hy hj
  have hhi := (hfull d hl' hw'' hv).2
  have ha := hacc rₛ (F.pinned rₛ)
  refine ⟨d.shapeLocalPaid hj g hH he (fun l hl =>
    d.shapeFill hj (Finset.mem_Ico.mp hl).2 hhi hp hK ha hcost (hprices l hl)),?_⟩
  intro l hl i hi hi'
  have hold := d.shapeOldStep (hret d hl' hw'') hs hj hw hn (fun i _ hk => hc i hk) hM hH hv
    ((balancing_norm F.pos.le hx).trans hv) hprice hshift
    (fun _ hi hk => d.shapeNearbyCharge g hg hq v X hj.le (r:=o) hi hk)
    hT₁ hp g hφ hm hd hT₃ hl hi hi'
  refine d.shapeLagged (δ:=δ) hj hi (Finset.mem_Ico.mp hl).2 hhi hp hK ha hcost
    (by linarith only [(div_le_iff₀ hδ₀).mp hA]) (hprices l hl) hT₁ ?_ hold
  exact hT₂.trans (Real.exp_le_exp.mpr (by linarith only [F.pos]))

theorem shapeFirstPrice (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (K θ M : ℝ) (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F.pinned rₛ) w A θ M) {C J : ℝ}, w ∈ Plate β J A →
      d.SafeCost → d.Certified → d.Pulses → RateProbes (F.pinned rₛ) K →
      ∀ (g : Regime C A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64)
        {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A → ∀ v : TangentV,
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      let X := Tangent.Match.ShapeSolve.test p a b Y v
      ∀ {j} (hj : j < Tangent.Radii.count A A θ),
        let H := d.shapeRequest p z.size v X j
        0 ≤ H → ∀ l ∈ between (F.pinned rₛ) A θ j, F.grid.t (l+1) ≤ A^o * F.grid.t 0 →
          d.shapePrice hj X l H (historyExponent m+52) := by
  obtain ⟨e,hs⟩ := ShapeGauges.relay_supply W φ ψ m hB hp o θ
  filter_upwards [hs M,eventually_ge_atTop (sensorCost q K),eventually_ge_atTop (q.setup.potential+3),
    price_uniform_eventually (o+e+2)]
    with A h₁ h₂ h₃ h₄ F rₛ w d C J hw hsafe hc hpu hpr g hg hq a b Y ha hb hY v z p X j hj H hH l hl ht
  obtain ⟨hf,hi,hv⟩ := h₁ d hw hj (Finset.mem_Ico.mp hl).1 (d.between_lt hj hl)
    ht hsafe (fun i _ hk => hc i hk) g hg hq ha hb hY v (le_refl (j+1))
  exact d.shapeOpening hj (Finset.mem_Ico.mp hl).2 (hpu hj) hpr h₂ h₃ ht hH hv hi hf (h₄ hH)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
