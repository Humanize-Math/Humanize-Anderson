import PaperAlignment.ShapeJumpRetained
import Critical.SpatialRestartCenterHigh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpMeanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpMeanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

variable {r : ℕ}
local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)

def shapeOldMean (hk : k ≤ endIndex) (X : TangentV) : Op :=
  ∫ z, d.shapeRow hk X z ∂ν₀

theorem shapeOldMeanEntry (hk : k ≤ endIndex) (X : TangentV) (x : PT) {Y : ℝ}
    (ht : Even.Capped ν₀ 128 (d.shapeRow hk X) Y) :
    ‖Reading.report (d.site hk).positive (d.shapeOldMean hk X) x‖ ≤
      (load₀).D k X + Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ k))ᶜ) *
        (Reading.report_bound.choose * (d.site hk).S * Y) := by
  let a := d.site hk
  let T := d.shapeRow hk X
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hk
  have he := d.shapeEntry hk X x
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have hc := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hh : Even.Capped ν₀ 128 (d.shapeSample hk X x) (Reading.report_bound.choose*a.S*Y) :=
    ht.weighted (by positivity) (.of_forall fun z =>
      Reading.report_bound.choose_spec.2 ha hu (T z) x)
  have hm := hh.safe_mean ((h₀).safe_meas p.bound) he
  by_cases hi : Integrable T ν₀
  · change ‖p.cubeEntry (h₀) (∫ b, T b ∂ν₀) x‖ ≤ _
    rw [p.cubeEntry_mean (h₀) _ hi]
    exact hm
  change ‖Reading.report a.positive (∫ b, T b ∂ν₀) x‖ ≤ _
  rw [integral_undef hi]
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
    inner_zero_right,mul_zero,norm_zero]
  exact (norm_nonneg _).trans hm

theorem shapeOldMeanBound (hk : k ≤ endIndex) (X : TangentV) (hr : d.ShapeRetention)
    (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : scaling w A (r₀) X ≤ Real.exp (13*A)*H) (x : PT) :
    ‖Reading.report (d.site hk).positive (d.shapeOldMean hk X) x‖ ≤
      (load₀).D k X + Real.exp (-A)*H := by

  have ht := hr.rows hk X hv hc
  refine (d.shapeOldMeanEntry hk X x ht).trans (add_le_add le_rfl ?_)
  have hp := (d.site hk).positive
  refine le_trans (b := d.penalty k * (Real.exp ((historyExponent m+53)*A)*H)) (le_of_eq ?_) ?_
  · unfold penalty
    field_simp [hp.ne',q.beta.ne'] <;> ring
  refine (mul_le_mul_of_nonneg_right (d.penalty_bound _ hr.report (hs _ hk)) (by positivity)).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add]
  ring_nf

theorem shapeOldMeanProbe (hk : k ≤ endIndex) (X : TangentV) (hr : d.ShapeRetention)
    (hs : d.SafeCost) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hc : scaling w A (r₀) X ≤ Real.exp (13*A)*H)
    (hd : (load₀).D k X ≤ A^r * H)
    (hT : (2*(|M*Real.log N|+1))^4 ≤ A^12) (x : UnitTorus) :
    ‖d.cubeProbe hk x (d.shapeOldMean hk X)‖ / scaling w A (r₀) X ≤
      A^(r+13)*H/scaling w A (r₀) X/2 := by
  let c := d.shapeOldMean hk X
  have ha := (F₀.pinned rₛ).pos
  have hA : 4 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have h₁ : 1 ≤ A := by linarith only [hA]
  let R := Tangent.Radii.radius N A θ k
  have hr' : 0 < R := d.fit.pos hk
  let Y := 2*A^r*H
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hb (p : PT) : ‖Reading.report (d.site hk).positive c p‖ ≤ Y := by
    refine (d.shapeOldMeanBound hk X hr hs hh hv hc p).trans ?_
    have he := mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)).trans
      (one_le_pow₀ h₁ (n:=r))) hh
    unfold Y
    linarith only [he,hd]
  let β₀ := Shot.cube R (M*Real.log N) x
  have he : ‖d.cubeProbe hk x c‖ ≤ (2*(|M*Real.log N|+1))^4 * Y := by
    change ‖(R^8)⁻¹ * ∫ p in β₀, (Reading.report (d.site hk).positive c p).re‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 8)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
      (C:=Y) (measure_lt_top _ _) ?_).trans (mul_le_mul_of_nonneg_left
        (Shot.cube_volume hr' (M*Real.log N) x) hy)) (by positivity)).trans_eq ?_
    · intro t _
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hb t)
    field_simp
    ring
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [div_right_comm (A^(r+13)*H)]
  refine div_le_div_of_nonneg_right
    ((he.trans (mul_le_mul_of_nonneg_right hT hy)).trans ?_) hσ.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),pow_add]
  refine le_trans (b:=4*(A^r*A^12*H)) (le_of_eq (by unfold Y;ring)) ?_
  exact (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A^r*A^12*H)).trans_eq (by ring)

theorem shapeOldMeanHigh (hk : k ≤ endIndex) (X : TangentV) (hr : d.ShapeRetention)
    (hC : rowCost β M N ≤ Real.exp (5*A)) (x : UnitTorus) :
    ‖d.cubeProbe hk x (d.shapeOldMean hk X)‖ / scaling w A (r₀) X ≤
      Real.exp ((historyExponent m+58)*A) := by
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hk
  let v := forward (r₀) w.2.1.2.1 X
  let σ := scaling w A (r₀) X
  let a := d.site hk
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have hσ : 0 < σ := Shot.factor_pos _ _ _ _
  have hx : ‖v‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; unfold v;rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _

  have ha := (F₀.pinned rₛ).pos
  have ht := hr.rows hk X (H:=σ) (hx.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [ha])) hσ.le))
    (le_mul_of_one_le_left hσ.le (Real.one_le_exp_iff.mpr (by positivity)))
  have he := ht.mean (by decide)
  have hb := p.cube_cost (h₀) hu (d.fit.pos hk) (M*Real.log N) (d.shapeOldMean hk X) x
  have hh := Shot.readingCost_pos (M*Real.log N)
  have hp := a.positive
  have hβ := q.beta
  rw [div_le_iff₀ hσ]
  refine hb.trans ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ Shot.readingCost (M*Real.log N)*a.S)).trans ?_)
  change Shot.readingCost (M*Real.log N)*a.S * (4/β^2 / a.S *
    (Real.exp ((historyExponent m+53)*A)*σ)) ≤ _
  rw [←mul_assoc,mul_assoc (Shot.readingCost _) a.S,mul_div_cancel₀ _ hp.ne']
  have hu' : Shot.readingCost (M*Real.log N) * (4/β^2) ≤ Real.exp (5*A) :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh (by norm_num : (1:ℝ) ≤ 2))
      (by positivity : 0 ≤ 4/β^2)).trans hC
  refine (mul_le_mul_of_nonneg_right hu' (by positivity)).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add]
  ring_nf


end Board
end Gauge
end Critical.Shield.Method.Vary
end
