import PaperAlignment.ShapeChordFirst

/-! Initial insertion budget at the first face. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {p : s.Shot y} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (s.grid.firstFace y)
local notation "Op" => UnitTorusOperator

local notation "X₀" => allowance β A
local notation "k₀" => s.grid.firstFace y

def chordCost (S γ : ℝ) (v : Input) (l : ℝ) : ℝ :=
  ‖v.2.1.2.2‖ + |S*v.2.1.1| + |v.2.1.2.1/γ| + |l|

theorem chordCost_kinetic (S γ : ℝ) (v : Input) (l : ℝ) :
    ‖v.2.1.2.2‖ ≤ chordCost S γ v l := by
  unfold chordCost
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem ShapeFlight.budget (r : p.ShapeFlight h ψ ρ C R σ t)
    (v : Input) (l : ℝ) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.shapeJet ψ ρ v l z‖)
      (X₀ * chordCost (c₀).S h.data.g v l) := by
  have hs := (c₀).positive
  have hg := h.data.g_positive
  have hg' : (h.data.g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hg₀ : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hu := zero_le_one.trans r.zones.big
  have hc := Major.fixed (P:=ν₁) (E:=E₀) (by decide : 0 < 256)
    (abs_nonneg ((c₀).S*v.2.1.1))
  have hk := ((r.trial.source.operator.lower (by decide : 256 ≤ 512)).less r.payment).scale
    (abs_nonneg (v.2.1.2.1/h.data.g))
  have hl := ((r.slope.operator.lower (by decide : 256 ≤ 512)).less r.payment).scale
    (abs_nonneg l)
  refine ((hc.add hk).add hl).mono ?_ (.of_forall fun z => ?_)
  · unfold chordCost
    rw [mul_add,mul_add,mul_add,mul_comm (allowance β A) |l|,
      mul_comm (allowance β A) |v.2.1.2.1/h.data.g|]
    exact add_le_add (add_le_add
      ((le_mul_of_one_le_left (abs_nonneg _) r.zones.big).trans
        (le_add_of_nonneg_left (mul_nonneg hu (norm_nonneg _)))) le_rfl) le_rfl
  have hev : v.2.1.2.1 • multiplication (h.noise z) =
      (v.2.1.2.1/h.data.g) • h.fresh φ z := by
    rw [scalar_swap,scalar_swap (v.2.1.2.1/h.data.g),fresh,freeNoise,← mul_smul,
      Complex.ofReal_div,div_mul_cancel₀ _ hg']
    rfl
  rw [shapeJet,map_sub,multiplication_one,map_smul,hev,← hg₀]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left
        (norm_smul_le (v.2.1.1:ℂ) (1:Op)) hs.le).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le) hs.le
    · refine (mul_le_mul_of_nonneg_left
        (norm_smul_le (v.2.1.2.1/h.data.g) (h.fresh φ z)) hs.le).trans_eq ?_
      rw [Real.norm_eq_abs,mul_left_comm]
  · refine (mul_le_mul_of_nonneg_left
      (norm_smul_le l (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g z)) hs.le).trans_eq ?_
    rw [Real.norm_eq_abs,mul_left_comm]

end Critical.Shield.Method.Vary.Gauge.Shot
end