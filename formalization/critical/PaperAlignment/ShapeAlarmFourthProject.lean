import PaperAlignment.ShapeChordFirstApplied
import PaperAlignment.ShapeSolveSystem

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmFourthProject : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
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

open Tangent
open Gauge.Shot (allowance)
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

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


open Tangent.Origin
open Tangent.Match.ShapeSolve (translate)

theorem project_after_centering (Z : Bloc →ₗ[ℝ] MatrixData) {g a b : ℝ} {Y : MatrixData}
    (hc : Z (1,a,b,Y) = 0)
    (hs : ‖Z (0,1,0,0)‖ ≤ 1/50)
    (hn : ‖Z (0,0,g,0)‖ ≤ 1/50)
    (hm : ∀ u, ‖Z (0,0,0,u) - u‖ ≤ 1/50 * ‖u‖)
    (x : Bloc) :
    ‖Z (translate Y (Tangent.Match.trial a b g x)) - x.2.2.2‖ ≤
      1/50 * Tangent.expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
  have he : translate Y (Tangent.Match.trial a b g x) =
      x.1 • (1,a,b,Y) + x.2.1 • (0,1,0,0) + x.2.2.1 • (0,0,g,0) +
      ((0,0,0,x.2.2.2) : Bloc) := by
    simp [translate,Tangent.Match.trial,Prod.smul_mk,mul_comm]
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,hc,smul_zero,zero_add,
    add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (hm _)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Tangent.expense,
    abs_of_nonneg (norm_nonneg _)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hn (abs_nonneg _))) le_rfl).trans_eq (by ring)

theorem first_project (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A τ : ℝ} {F : ShapeGauges W φ ψ m B A}
    {r₀ : Shape} {w : Input} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (f : Fit N A τ)
    (U : ℕ → Bloc → (ℕ → Ω) → Op), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    let σ := Tangent.Radii.radius N A τ 0
    let j := F.grid.firstFace (Real.log σ)
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    let d := shapeSensor hw f hu U
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ∀ a b H, d.rows.z 0 (1,a,b,H) = 0 → ∀ x : Bloc,
      ‖Tangent.Match.project (d.symbol 0 (translate H (Tangent.Match.trial a b g x))) - x.2.2.2‖ ≤
        1/50 * Tangent.expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
  filter_upwards [segment_noise_column W φ ψ m B J q.beta hu,
    segment_matrix_column W φ ψ m B J q.beta hu,
    segment_scalar_small W φ ψ m B J hu,
    grows.eventually (eventually_ge_atTop (100:ℝ)),eventually_ge_atTop (100:ℝ)]
    with N hn hM hs hx hN
  intro A τ F r₀ w hw f U hp hq σ j h g d ha hv a b H he x
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  have hv' : (ν₀).real (h.safe j)ᶜ ≤ 1/100 := by
    refine hv.trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp A,f.low,hN])
  refine project_after_centering (d.rows.z 0) he ?_ ?_ ?_ x
  · unfold d
    rw [same_matrix hw f hu U e' 0 (0,1,0,0) rfl]
    refine (hs (u₀:=r₀) (F.pinned r₀) hw f hp hq ha e').trans ?_
    have h₀ : 1 ≤ root N := by linarith only [hx]
    refine (zpow_le_zpow_right₀ h₀ (by decide : (-25:ℤ) ≤ -1)).trans ?_
    rw [zpow_neg_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hx])
  · unfold d
    rw [same_matrix hw f hu U e' 0 (0,0,g,0) rfl]
    exact hn (u₀:=r₀) (F.pinned r₀) hw f hp hq ha e'
  intro u
  unfold d
  rw [same_matrix hw f hu U e' 0 (0,0,0,u) rfl]
  exact hM (u₀:=r₀) (F.pinned r₀) hw f hp hq ha hv' e' u

end ShapeGauges
end Critical.Shield.Method.Vary
end
