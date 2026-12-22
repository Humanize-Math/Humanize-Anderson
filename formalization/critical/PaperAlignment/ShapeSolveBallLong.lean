import PaperAlignment.ShapeSolveBall
import PaperAlignment.ShapeJumpFork

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveBallLongOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local notation "e" => torusOperatorMode 1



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
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
open Shot.Backheat Room
local notation "σ₀" => scanScale X

variable {o p' : ℕ}

variable {L K : ℝ} {r b : ℕ}

theorem early_fed_row (hk : k ≤ endIndex) (hi : i < k)
    (hs : board.SafeCost) (hn₀ : 0 < scanScale X) (hp : 128 ≤ p')
    (hh : ‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ L)
    (hS : (board.site (hi.le.trans hk)).S ≤ A^o*(stage).startTime)
    (hT : Even.Capped ν₀ p' (inputJet (stageRoom) (rad 0) X (indices i)) (L/(stage).startTime))
    (hU : Even.Capped ν₀ p' (fedValue board (hi.le.trans hk) X (indices i)) (L/(stage).startTime))
    (x : UnitTorus) :
    Even.Bound ν₀ p' ((motionRows board X k i).read x) (rowPrice (stage) M N o*L/σ₀) := by
  let hj := hi.le.trans hk
  let a := board.site hj
  let G := Real.exp (24*A)
  let c := 4/β^2 / a.S
  have h₁ := F.pos
  have hℓ := (norm_nonneg _).trans hh
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr (by positivity)
  have hp' : p' ≠ 0 := by omega
  have hs₁ : Even.Capped ν₀ p' (board.shapeRow hj X) (c*(orbital (stage) o*L)) :=
    fed_packed board le_rfl hj X hp' hS hℓ hh hT hU
  have hs₂ : Even.Capped ν₀ p' (board.shapeRow hj X) (G*(c*(orbital (stage) o*L))) :=
    hs₁.mono (le_mul_of_one_le_left hs₁.pos hG)
  refine (fed_packed_row board hs hk X hn₀ hi hp
    (hs₁.mono_measure Measure.restrict_le_self) hs₂ x).mono ?_
  have h₃ := a.positive
  change Shot.readingCost _ * a.S * (3*(c*(orbital (stage) o*L))) / σ₀ ≤ _
  unfold rowPrice c
  apply le_of_eq
  congr 1
  field_simp [h₃.ne',q.beta.ne']
  ring

theorem early_walk
    (hw : w ∈ Plate β J A) (hφ : 2*(Critical.TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hj : j < endIndex) (hc : ((j+1:ℕ):ℝ) ≤ A)
    (hb : ∀ i < j+1, ∀ hi : i ≤ endIndex, board.Calibrated hi)
    (hu : ∀ l ≤ F.grid.k, ‖push (endLevel) ((stageRoom).channels l)‖ ≤ A/(stage).startTime)
    (hs : board.SafeCost) (hp : 128 ≤ 2*p')
    (hT : ∀ i ≤ j, Even.Capped ν₀ (2*p') (inputJet (stageRoom) (rad 0) X (indices i))
      (A^(r+5)*D/(stage).startTime))
    (hD : shortSize (stage) (forward (rad 0) w.2.1.2.1 X) ≤ D)
    (hS : ∀ i ≤ j, ∀ hi : i ≤ endIndex, (board.site hi).S ≤ A^o*(stage).startTime)
    (htr : ∀ i ≤ j, prefixRate m (level (stage) N τ i) ≤ A^b)
    (hk : k ≤ j+1)
    (hl : l ≤ F.grid.k) (hL : prefixRate m l ≤ A^b) :
    Even.Capped ν₀ (2*p') (fedValue board (hk.trans hj) X l)
      (((1+linearTransfer (stage) M N p' o b)^(k+1)*(A^(r+5)*D))/(stage).startTime) := by
  have hA := F.pos
  have hτ := (stage).startTime_pos
  have hd := (shortSize_nn (stage) _).trans hD
  let T := linearTransfer (stage) M N p' o b
  have ht := linearTransfer_nn (stage) M N p' o b
  have ht' : 1 ≤ 1+T := le_add_of_nonneg_right ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hv := rowPrice_nn (stage) M N o
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let L := (1+T)^k*(A^(r+5)*D)
    have hℓ : 0 ≤ L := by unfold L; positivity
    have hu' : A^(r+5)*D ≤ L := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht')
    have hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((motionRows board X k i).read t)
        (rowPrice (stage) M N o*L/σ₀) := by
      intro i hi x
      have hi' : i ≤ j := Nat.le_of_lt_succ (hi.trans_le hk)
      have h₁ : 0 < scanScale X := by rw [board.shapeFactor_eq X];exact Shot.factor_pos _ _ _ _
      refine early_fed_row board (hk.trans hj) hi hs h₁ hp ?_ (hS _ hi' _)
        ((hT i hi').mono (div_le_div_of_nonneg_right hu' hτ.le)) ?_ x
      · refine le_trans ?_ (hD.trans ((le_mul_of_one_le_left hd (one_le_pow₀
          (by linarith only [(stage).large] : 1 ≤ A))).trans hu'))
        unfold shortSize
        have := (stage).startTime_pos
        exact le_add_of_nonneg_left (by positivity)
      have hf := ((stage).scheduled board.fit board.small (hi.le.trans (hk.trans hj))).bound
      refine (ih i hi (hi.le.trans hk) hf (htr i hi')).mono ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht' hi) (by positivity)) hτ.le
    have hx := fed_linear_motion board hw hφ hm (hk.trans hj)
      (by rw [board.shapeFactor_eq X]; exact Shot.factor_pos _ _ _ _) ((Nat.cast_le.mpr hk).trans hc)
      (fun i hi => hb i (hi.trans_le hk)) hl (hu l hl) (by omega : p' ≠ 0) (mul_nonneg hv hℓ) hq
    refine hx.mono ?_
    have hnn := Even.linearPair_one p'
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    refine le_trans (b:=T*L/(stage).startTime) (le_of_eq ?_) ?_
    · unfold T linearTransfer
      ring
    rw [pow_succ',mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hℓ) hτ.le

end ShapeGauges
end Critical.Shield.Method.Vary
end
