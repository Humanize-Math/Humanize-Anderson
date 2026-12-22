import PaperAlignment.ShapeChordRows
import PaperAlignment.ShapeChordFace

/-! A direct bound on the scalar row in the pure shape direction.
Only an operator moment at the initial scale and a deterministic
history amplification factor are used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordUnitCostOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
open Gauge.Shot (sandwich_pairing chordCost allowance)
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

open TwoLoop.Physical (obs)
open Outer.Start
open scoped ENNReal

theorem row_major {Ω' : Type} [MeasurableSpace Ω'] {P' : ProbabilityMeasure Ω'}
    {s : Set Ω'} {u : Ω' → ℝ} {a : ℝ} (hm : Major P' s 256 (fun z => ‖u z‖) a) :
    |∫ z in s, u z ∂(P' : Measure Ω')| ≤ a := by
  have hh := (hm.lower (by decide : 1 ≤ 256)).close
  rw [Nat.cast_one,eLpNorm_one_eq_lintegral_enorm] at hh
  have he := (enorm_integral_le_lintegral_enorm _).trans hh
  rwa [← ofReal_norm_eq_enorm,ENNReal.ofReal_le_ofReal_iff hm.1,Real.norm_eq_abs] at he

theorem unit_insert (hs : (c₀).S ≤ 1) (z : ℕ → Ω) (D : Op) :
    ‖(c₀).S * obs 0 (Gauge.Shot.sandwich (c₀) z 0 D)‖ ≤
      (4/β^2)*((c₀).S * ‖D‖) := by
  let f := torusOperatorMode 1 (0:Grid 4)
  have he : ‖(c₀).G z f‖ ≤ (c₀).S/β := by
    refine ((c₀).G z).le_opNorm f |>.trans ?_
    rw [show ‖f‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one]
    exact ((c₀).solve z).choose_spec.2
  have hz : kineticJet 0 (Gauge.Shot.lift (c₀) z f) = 0 := by
    have hh := kinetic_shift 0 0 1 (Gauge.Shot.lift (c₀) z f)
    simp only [one_smul,add_zero,Complex.ofReal_one] at hh
    exact (add_left_cancel ((add_zero _).trans hh)).symm
  have ha := (c₀).positive
  have hb := (c₀).base_pos
  have hβ := q.beta
  have hl := Spatial.base_bound (c₀) hs
  change ‖(c₀).S * (⟪f,Gauge.Shot.sandwich (c₀) z 0 D f⟫_ℂ).re‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha,← inner_conj_symm,Complex.conj_re,sandwich_pairing,
    hz,zero_add,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (c₀).base)]
  have hu := (Complex.abs_re_le_norm (⟪D ((c₀).G z f),(c₀).G z f⟫_ℂ)).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul (((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)))) he (norm_nonneg _) (by positivity)))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu (sq_nonneg _)) ha.le).trans ?_
  have hsq : (c₀).S^2 ≤ 4*(c₀).base^2 := by nlinarith only [pow_le_pow_left₀ (by positivity) hl 2]
  calc
    _ = ((c₀).S*‖D‖/β^2/(c₀).base^2) * (c₀).S^2 := by ring
    _ ≤ ((c₀).S*‖D‖/β^2/(c₀).base^2) * (4*(c₀).base^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by
      rw [mul_left_comm _ (4:ℝ),div_mul_cancel₀ _ (sq_pos_of_pos hb).ne']
      ring

end ShapeGauges
end Critical.Shield.Method.Vary
end