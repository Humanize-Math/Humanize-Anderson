import PaperAlignment.EarlierFocusedReach
import PaperAlignment.EarlierFocusedTwins

/-! Finite propagation of all parallel insertions from the earlier restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRangeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


theorem earlier_short_jump_sum (s : Gauge W φ m B A)
    (Q : ℕ → C(UnitTorus,ℝ)) (H : Finset ℕ)
    (hH : ∀ j ∈ H, Real.sqrt (s.grid.t (j+1)) ≤ r) :
    ShortJump r (∑ j ∈ H, s.update j (Q j)) := by
  classical
  intro x R f hf
  rw [ContinuousLinearMap.sum_apply]
  induction H using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy
    exact fun _ => hy
  | @insert j H hj ih =>
    rw [Finset.sum_insert hj]
    exact ((update_support s j _ hf).mono (add_le_add le_rfl (div_le_div_of_nonneg_right
      (hH j (Finset.mem_insert_self _ _)) (by norm_num)))).add
        (ih fun l hl => hH l (Finset.mem_insert_of_mem hl))

def jumpOperator (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  -(scaling w A (r₀) X) • d.changeSum y hi X z

theorem jumpOperator_short (d : Board s w N θ M) (e : s.Shot y) (hi : i ≤ endIndex)
    (X : TangentV) (z : ℕ → Ω) : ShortJump (Real.exp y) (d.jumpOperator y hi X z) := by
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  intro x R f hf
  refine ShortJump.smul (r:=Real.exp y) (earlier_short_jump_sum s (d.inserted hi X z)
    (Finset.Ico (ind i) (s.grid.firstFace y)) ?_) (-(scaling w A (r₀) X)) hf
  intro j hj
  exact Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,
    (s.grid.increasing (Finset.mem_Ico.mp hj).2 e.bound).trans ht⟩

theorem EarlierOn.grow {T : Op} (h : EarlierOn x R T F) (h' : F ≤ G) :
    EarlierOn x R T G := fun v hv =>
  (h v hv).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))

def jumpEdge (d : Board s w N θ M) (e : s.Shot y) (hi : i ≤ endIndex) (X : TangentV)
    (z : ℕ → Ω) (p : PT) :=
  Reading.jump (d.point e) z (d.jumpOperator y hi X z) p

def jumpMist (d : Board s w N θ M) (y : ℝ) (hi : i ≤ endIndex) (X : TangentV)
    (z : ℕ → Ω) :=
  ‖d.jumpOperator y hi X z‖ * Real.exp (-(earlierDecay q/2*(A^2/10)))

theorem jump_scaled {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (h : EarlierOn x R (d.earlierFrozenPrefix hi X z (s.grid.firstFace y))
      (G*(Z/(scaling w A (r₀) X*(Real.exp y)^2))))
    (hu : G*Z ≤ Y) : EarlierOn x R (d.jumpOperator y hi X z) (Y/(d.point e).S) := by
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (h.scale (-(scaling w A (r₀) X))).grow ?_
  rw [norm_neg,Real.norm_of_nonneg hσ.le,d.point_time e]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hu (sq_nonneg _))
  field_simp <;> ring

theorem jump_scaled_change {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (h : EarlierOn x R (d.earlierFrozenPrefix hi X z' (s.grid.firstFace y) -
      d.earlierFrozenPrefix hi X z (s.grid.firstFace y))
      (K*(G*(Z/(scaling w A (r₀) X*(Real.exp y)^2))*F)))
    (hu : G*Z ≤ Y) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hF : 0 ≤ F) (hE : F ≤ E) :
    EarlierOn x R (d.jumpOperator y hi X z' - d.jumpOperator y hi X z) (K*(Y/(d.point e).S*E)) := by
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [jumpOperator,jumpOperator,←smul_sub]
  refine (h.scale (-(scaling w A (r₀) X))).grow ?_
  rw [norm_neg,Real.norm_of_nonneg hσ.le,d.point_time e]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_right hu (sq_nonneg _)) hE hF (by positivity)) hK)
  field_simp <;> ring

theorem jump_mist_scale {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hs : Alarm.Thermal.Slender y) (hY : 0 ≤ Y) (hh : d.jumpMist y hi X z ≤ Y*E) (hE : 0 ≤ E) :
    ‖d.jumpOperator y hi X z‖ *
      Real.exp (-(earlierDecay q/2*((A^2*Real.exp y)/Real.exp y/10))) ≤ Y/(d.point e).S*E := by
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  exact hh.trans (mul_le_mul_of_nonneg_right (le_div_iff₀ (d.point e).positive |>.mpr
    (mul_le_of_le_one_right hY (d.earlier_columns e hs z).2.2.1)) hE)

end Board
end Gauge
end Critical.Shield.Method.Vary