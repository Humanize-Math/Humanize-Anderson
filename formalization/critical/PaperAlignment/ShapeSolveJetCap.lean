import PaperAlignment.ShapeSolveHigh

/-! A coarse history bound for the discarded events. Both original mollifiers enter explicitly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveCapOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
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


open Tangent.Even
open scoped ENNReal



theorem shape_ceiling (hc : (F.pinned r₀).Account (Real.exp (2*A))) :
    B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2)) ≤ Real.exp (8*A) := by
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hb := ((F.pinned r₀).start 0).hb
  have hi : B/h.data.i.ε^2 ≤ Real.exp (2*A)^3 := by
    refine le_trans ?_ hc.ceiling
    rw [div_eq_mul_inv,←inv_pow]
    have hu : h.data.i.ε⁻¹ = Real.exp (h.data.i.length) :=
      (one_div _).symm.trans (Real.exp_log (one_div_pos.mpr h.data.i.positive)).symm
    rw [hu,←Real.exp_nat_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he,h.hi])) hb.le
  rw [div_eq_mul_inv]
  refine (mul_le_mul hi hc.bottom (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  push_cast
  ring_nf

theorem shape_cap (hc : (F.pinned r₀).Account (Real.exp (2*A)))
    (hg : h.data.g ≤ 1) (hh : 0 ≤ H) (v : Input) (l : ℝ)
    (hv : ‖v.2.1‖ ≤ Real.exp (13*A)*H) (hl : |l| ≤ Real.exp (13*A)*H) :
    Real.exp (historyExponent m*A)*feeCap h v l ≤
      Real.exp ((historyExponent m+27)*A)*H := by
  have hs : (F.pinned r₀).reserve ≤ Real.exp (8*A) := by
    refine hc.reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have hm := (norm_fst_le v.2.1).trans hv
  have hu := (norm_fst_le v.2.1.2).trans ((norm_snd_le v.2.1).trans hv)
  have hk := (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans hv)
  rw [Real.norm_eq_abs] at hm hu
  have h₀ : 1 ≤ Real.exp (8*A) := Real.one_le_exp_iff.mpr (by linarith only [F.pos])
  have h₁ : Real.exp (6*A) ≤ Real.exp (8*A) := Real.exp_le_exp.mpr (by linarith only [F.pos])
  have h₂ : 5 ≤ Real.exp (6*A) := by linarith only [Real.add_one_le_exp (6*A),(F.pinned r₀).large]
  have hr := mul_le_mul hk hs (F.pinned r₀).reserve_pos.le (by positivity)
  have ht := mul_le_mul (shape_ceiling h hc) hu (abs_nonneg _) (by positivity)
  have hp := mul_le_mul hg (mul_le_mul hl (add_le_add h₁ h₁) (by positivity) (by positivity))
    (by positivity) zero_le_one
  have hq := mul_le_mul h₀ hm (abs_nonneg _) (by positivity)
  rw [one_mul] at hq
  have hy : feeCap h v l ≤ Real.exp (27*A)*H := by
    refine (add_le_add hr (add_le_add (add_le_add ht hp) hq)).trans ?_
    refine le_trans (le_of_eq (show _ = 5 * Real.exp (8*A) * (Real.exp (13*A)*H) by ring)) ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (by positivity)).trans_eq ?_
    rw [←Real.exp_add,←mul_assoc,←Real.exp_add]
    ring_nf
  rw [add_mul,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le

end ShapeGauges
end Critical.Shield.Method.Vary
