import PaperAlignment.ShapeSolvePath
import Critical.AnnulusEvenPay

/-! The local price for the insertion jump along an interpolated history. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePatchOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Board (Edge coefficient patch_split coefficient_pos far_charge)
open scoped ENNReal
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "PT" => UnitTorus × UnitTorus

local notation "upper₀" => shapeCell board.room board.fit board.small (j+1)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "cut₀" => A^2*Real.sqrt (Contact.S (upper₀))
local notation "reserve₀" => Sensor.reserve N H

def localMajorant (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) (x : UnitTorus) (T : ℕ → ℝ) :=
  (stageRoom).ActiveMajor z (v₀ X) (integratedPath board hj X z)
    x (cut₀) (indices j) (indices (j+1)) T

def localPrice (T : (ℕ → Ω) → ℕ → ℝ) (z : ℕ → Ω) :=
  (upper₀).S * Room.payment (stage) (indices j) (indices (j+1)) (T z)

def jumpSize (hj : j < endIndex) (X : Bloc) (z : ℕ → Ω) :=
  ‖(restart₀ hj X).insertion z - (restart₀ hj X).incoming z‖

def LocalBill (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  ∀ x : UnitTorus, ∃ T : (ℕ → Ω) → ℕ → ℝ,
    (∀ᵐ z ∂(μ₀), localMajorant board hj X z x (T z)) ∧
    Even.Capped (μ₀) 128 (localPrice (j:=j) board T) (Sensor.reserve N H/2 / coefficient β)

theorem physical_jump_patch (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) (x : PT) :
    ∀ᵐ z ∂(μ₀), ∀ (T : ℕ → ℝ) (E : ℝ),
      localMajorant board hj X z x.2 T →
      Edge (upper₀) z x.2 (cut₀) E →
      ‖(restart₀ hj X).jump x z‖ ≤ Board.patchBill β (upper₀).S (jumpSize board hj X z) E
        (Room.payment (stage) (indices j) (indices (j+1)) T) := by
  filter_upwards [physical_path board hj hr X] with z hz
  intro T E hm he
  have ha : (upper₀).S ≤ 1 :=
    (shapeCell_scale board.room board.fit board.small (show j+1 ≤ endIndex from hj)).trans_le
      ((d₀).short _ hj)
  have heq := Board.patch_jump (upper₀) (stageRoom) z x (v₀ X)
    (integratedPath board hj X z) ha (board.level_le hj (Nat.le_succ j) hr) hm he hz
  obtain ⟨hu,hl⟩ := physical_endpoints board hj X z
  unfold Sensor.Pair.jump jumpSize
  rw [hu,hl]
  exact heq

private theorem insert_prices {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ} {a b e : ℝ} {T : Z → ℂ}
    (hf : Even.Capped μ 128 f e) (hg : Even.Capped μ 128 g (H/2/b))
    (ha : 0 ≤ a) (hb : 0 < b) (he : a*e ≤ H/2)
    (hT : AEStronglyMeasurable T μ)
    (h : ∀ᵐ z ∂μ, ‖T z‖ ≤ a*f z + b*g z) :
    eLpNorm T 128 μ ≤ ENNReal.ofReal H := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have hx := (hF.scale a).add (hG.scale b) (by decide)
  rw [Real.norm_of_nonneg ha,Real.norm_of_nonneg hb.le,mul_div_cancel₀ _ hb.ne'] at hx
  have hy : Even.Capped μ 128 T (a*e+H/2) := by
    refine ⟨_,hx,?_⟩
    filter_upwards [hf,hg,h] with z h₁ h₂ h₃
    exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) h₁) ha) (mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self _) h₂) hb.le))
  simpa only [Nat.cast_ofNat] using ((hy.bound hT).mono (by linarith only [he] :
    a*e+H/2 ≤ H)).upper


theorem physical_jump_paid (hj : j < endIndex) (hr : Regime C N τ) (hh : 0 ≤ H)
    (hc : 64*(Reading.pulseCost/β) ≤ A)
    {E L : ℝ} (he : 0 ≤ E) (he' : E ≤ 1) (ht : L ≤ Real.exp (13*A)*H)
    (hs : Even.Capped (μ₀) 128 (fun z => jumpSize board hj X z * E)
      (Real.exp (-(16:ℝ)*A)*L))
    (hedge : ∀ z x, Edge (upper₀) z x (cut₀) E)
    (h : LocalBill board hj X H) (x : PT) :
    eLpNorm ((restart₀ hj X).jump x) 128 (μ₀) ≤ ENNReal.ofReal (reserve₀) := by
  obtain ⟨T,ha,h₁⟩ := h x.2
  have he₁ := Reading.pulseCost_nn
  have he₂ := q.beta
  refine insert_prices hs h₁ ?_ (coefficient_pos q.beta)
    (far_charge q.beta hc hr.ready.large board.fit.low hh ht)
    ((physical_admissible board hj hr X).insertion x).1 ?_
  · positivity
  filter_upwards [physical_jump_patch board hj hr X x,ha] with z hz hA
  have hp := (upper₀).positive
  have hu : (upper₀).S ≤ 1 :=
    (shapeCell_scale board.room board.fit board.small (show j+1 ≤ endIndex from hj)).trans_le
      ((d₀).short _ hj)
  refine (hz _ E hA (hedge z x.2)).trans (patch_split q.beta hp.le hu
    (norm_nonneg _) he he' ?_)
  exact Finset.sum_nonneg fun l hl => mul_nonneg
    (div_nonneg q.setup.nonneg (F.grid.pos _).le) (hA l hl).1

end ShapeGauges
end Critical.Shield.Method.Vary
end
