import PaperAlignment.ShapeJumpCube
import PaperAlignment.ShapeMovedHigh
import Critical.AnnulusFrozenRegister

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpRetainedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpRetainedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpRetainedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual
local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)

structure ShapeRetention (d : Board (F₀.pinned rₛ) w N θ M) : Prop where
  rows : ∀ {i} (hi : i ≤ endIndex) (X : TangentV) {H : ℝ},
    ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
    scaling w A (r₀) X ≤ Real.exp (13*A)*H →
    Capped ν₀ 128 (d.shapeRow hi X)
      ((4/β^2 / (d.site hi).S)* (Real.exp ((historyExponent m+53)*A)*H))
  report : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A

theorem shapeRetention (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1}
      {N θ M : ℝ} {w : Input} (d : Board (F.pinned r) w N θ M), A/2 ≤ -w.1 →
      d.room.self_of_nhds.data.g ≤ 1 → d.ShapeRetention := by
  filter_upwards [shape_jet_full (by decide : 0 < (128:ℕ)) W φ ψ m B hM,
    shape_account W φ ψ m B,shape_coord_small (W:=W) (B:=B) φ ψ m, annularGain_large 64,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A ha hb hc hu hp F r N θ M w d hl ht
  refine ⟨?_,hp⟩
  intro i hi X H hv hs
  let sf := F.pinned r
  let l := level sf N θ i
  have hj : l ≤ F.grid.k := (sf.scheduled d.fit d.small hi).bound
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) (Real.exp_pos _)
  have he : ‖normalization A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H := by
    rw [d.shapeFactor_eq X,Real.norm_of_nonneg (Shot.factor_pos _ _ _ _).le]
    exact hs
  have hf := fedValue_price d hi X hu (hc (r:=r) d.room.self_of_nhds hl _) he l hj
  have hj' := ha d.room.self_of_nhds hl ht hj hv
  refine (d.shapeRowCap hi X hj' hf).mono (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (by positivity) (d.site hi).positive.le))
  have hk := bill_price (s:=sf) (hb r sf)
    (by linarith only [historyExponent_nonneg m] : 10 ≤ historyExponent m + 10)
  have hk' := le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) hk
  have h₀a := F.pos
  have h₁ : kineticCost sf * ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hk' hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [h₀a])) hh
  have h₂ : Real.exp ((historyExponent m+27)*A) ≤ Real.exp ((historyExponent m+52)*A) :=
    Real.exp_le_exp.mpr (by linarith only [h₀a])
  refine (add_le_add h₁ (add_le_add (mul_le_mul_of_nonneg_right h₂ hh) le_rfl)).trans ?_
  have h₃ : 3 ≤ Real.exp A := by linarith only [sf.large,Real.add_one_le_exp A]
  rw [show (historyExponent m+53)*A=A+(historyExponent m+52)*A by ring,Real.exp_add]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le) hh)

theorem shapeRetainedRow (hr : d.ShapeRetention) (hs : d.SafeCost) (hk : k ≤ endIndex) (hj : j < k)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : (σ₀) ≤ Real.exp (13*A)*H) (t : UnitTorus) :
    Bound ν₀ 128 ((motionRows d X k j).read t)
      ((2*(|M*Real.log N|+1))^4 * (2*(charge₀).D j X + Real.exp (-A)*H) / (σ₀)) := by
  let i := hj.le.trans hk
  have he := hr.rows i X hv hc
  let p := (F₀.pinned rₛ).scheduled d.fit d.small i
  have hb := (d.shapeCube i X he t).indicator ((h₀).safe_meas p.bound)
  let c := scaling w A (r₀) X
  have hc' : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hme : Measurable ((motionRows d X k j).read t) :=
    (motionRows d X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine (hb.weighted (by positivity : 0 ≤ c⁻¹) hme.aestronglyMeasurable ?_).mono ?_
  · filter_upwards [motionRows_eq d hk X hj] with z hz
    rw [hz t,d.shapeFactor_eq X,Real.norm_eq_abs]
    by_cases h : z ∈ d.good
    · rw [indicator_of_mem h,indicator_of_mem (show z ∈ (h₀).safe (level (F₀.pinned rₛ) N θ j) from d.safe j (hj.trans_le hk) h)]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),inv_mul_eq_div,Real.norm_eq_abs]
      exact le_rfl
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  rw [inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (by positivity)) hc'.le
  have hp := (d.site i).positive
  refine le_trans (b := d.penalty j * (Real.exp ((historyExponent m+53)*A)*H)) (le_of_eq ?_) ?_
  · unfold penalty
    field_simp [hp.ne',q.beta.ne'] <;> ring
  refine (mul_le_mul_of_nonneg_right (d.penalty_bound _ hr.report (hs _ i)) (by positivity)).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add]
  ring_nf

variable {r D : ℕ}

theorem shapeRetainedRegister (hr : d.ShapeRetention) (hs : d.SafeCost) (hj : j < endIndex)
    (hl : l ∈ between (F₀.pinned rₛ) N θ j) (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hL : 10 ≤ L)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hf : (σ₀) ≤ Real.exp (13*A)*H) (hp : Price A D 15)
    (hd : ∀ i, j-r ≤ i → i ≤ j → (charge₀).D i X ≤ A^r * H) :
    d.shapeRegister J j l (j-r) D 15 (A^(r+13)*H/(σ₀)) (Real.exp (L*A)) X := by
  have ha := (F₀.pinned rₛ).pos
  have hu : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  refine ⟨hj,hl,hw,hn,hc,hp,by positivity,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL ha.le),?_⟩
  intro i hi hi' t
  exact (d.shapeRetainedRow hr hs hj (Nat.lt_succ_of_le hi') hh hv hf t).mono
    (div_le_div_of_nonneg_right (segment_price hm (by linarith only [(F₀.pinned rₛ).large])
      d.fit.positive.le d.fit.low hh (hd i hi hi')) hu.le)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
