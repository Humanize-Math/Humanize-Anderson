import PaperAlignment.ShapeSweepJetSensor

/-! Conversion from the scaled velocity bounds in the three closing rows
to the norm bound needed for the unscaled difference quotient. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetSpeed : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {a : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

open Lifts (MatrixData)
open Tangent.Radii
open scoped ENNReal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ C K L : ℝ} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
    (d : Fit N A τ) (hu : β ≤ 1/100000000)
    {U : ℕ → Bloc → (ℕ → Ω) → Op}
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "centre" => hw.self_of_nhds

theorem speed_bound {u : State} (h : (F.pinned r₀).Room w) (hL : A ≤ -w.1)
    (hA : 64 ≤ A) (hP : Match.ShapeSolve.price C K ≤ A)
    (hs : Real.exp (-6*(-w.1))*|u.1| ≤ 1/100)
    (hv : (-w.1)^2*|2*w.2.1.2.1*u.2.1| ≤ Match.ShapeSolve.price C K)
    (ht : (-w.1)*‖u.2.2‖ ≤ Match.ShapeSolve.price C K) :
    0 < w.2.1.2.1 ∧ w.2.1.2.1 ≤ 1 ∧
    ‖((0,u,0) : Input)‖ ≤ Real.exp (8*A) := by
  have hp := Real.sqrt_pos.mpr h.pos
  have hg : 0 < w.2.1.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le h.inside.strength.1) hp.le
  have hl : 8 ≤ Real.sqrt (-w.1) := Real.le_sqrt_of_sq_le (by linarith only [hA,hL])
  have hg' : w.2.1.2.1 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h.inside.strength.2,hl,Real.pi_le_four]
  have he : A ≤ Real.exp (8*A) := by linarith only [hA,Real.add_one_le_exp (8*A)]
  have he' := hP.trans he
  have hx : |u.1| ≤ Real.exp (8*A) := by
    rw [neg_mul,Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)] at hs
    refine hs.trans ((mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)).trans ?_)
    exact Real.exp_le_exp.mpr (by linarith only [h.hi,hA])
  have hq : Real.sqrt (-w.1) ≤ (-w.1)^2 := by
    refine (Real.sqrt_le_iff.mpr ⟨h.pos.le,?_⟩ : Real.sqrt (-w.1) ≤ -w.1).trans ?_ <;>
      nlinarith only [h.lo]
  have hh : 1 ≤ (-w.1)^2*(2*w.2.1.2.1) := by
    linarith only [h.inside.strength.1,mul_le_mul_of_nonneg_left hq hg.le,Real.one_le_pi_div_two]
  have hy : |u.2.1| ≤ Real.exp (8*A) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*w.2.1.2.1),← mul_assoc] at hv
    exact (le_mul_of_one_le_left (abs_nonneg _) hh).trans (hv.trans he')
  have hz := (le_mul_of_one_le_left (norm_nonneg _) h.lo).trans (ht.trans he')
  refine ⟨hg,hg',?_⟩
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs u.1,Real.norm_eq_abs u.2.1,norm_zero,norm_zero]
  exact max_le (Real.exp_pos _).le (max_le (max_le hx (max_le hy hz)) (Real.exp_pos _).le)

end ShapeGauges
end Critical.Shield.Method.Vary
end
