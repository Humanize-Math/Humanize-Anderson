import PaperAlignment.ShapeReadSize
import Critical.TangentFourthExpense

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segFourthBound : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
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


open Tangent.Origin Tangent.Match Tangent.Match.ShapeSolve Tangent.Radii
open Outer.Start Outer.Modulation
variable {σ g t K C R a b M : ℝ} {Y : MatrixData}


theorem price_slope {D U : ℝ} (hg : 0 < g) (ht : 50 ≤ t) (hk : 0 ≤ K) (hk' : K ≤ t)
    (hi : 1 ≤ (2*g)*t^50) (hl : g*t^30 ≤ 1) (ha : |a| ≤ t^(-79:ℤ))
    (hb : |b| ≤ K*(g^2)^2) (hy : ‖Y‖ ≤ K/200*g^2) (hu : D+3 ≤ U) :
    g^2*(D/t^2) + |a| * t^(-30:ℤ) + |b/g| * (1/50) + t^(-5:ℤ)*‖Y‖ ≤
      U*g*(g/t^2) := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have h₁ : |a| * t^(-30:ℤ) ≤ g^2/t^2 := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [← zpow_add₀ ht₀.ne',show (-79:ℤ) + -30 = -↑(109:ℕ) by decide,
      zpow_neg,zpow_natCast,le_div_iff₀ (by positivity),
      show t^109=t^107*t^2 by ring,mul_inv_rev, mul_assoc, mul_comm (t^107)⁻¹,
      ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul,
      inv_le_iff_one_le_mul₀ (by positivity)]
    calc
      1 ≤ (2*g*t^50)^2 := one_le_pow₀ hi
      _ = 4*t^100*g^2 := by ring
      _ ≤ t^7*t^100*g^2 := by
        have h₀ : 4 ≤ t^7 := (show 4 ≤ t by linarith).trans (le_self_pow₀ ht' (by decide))
        gcongr
      _ = _ := by ring
  have h₂ : |b/g| * (1/50) ≤ g^2/t^2 := by
    rw [abs_div,abs_of_pos hg]
    refine (mul_le_of_le_one_right (by positivity) (by norm_num : (1:ℝ)/50 ≤ 1)).trans ?_
    rw [div_le_iff₀ hg]
    refine hb.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ t*(g^2)^2*t^2 := by gcongr
      _ = g^2*g*(g*t^3) := by ring
      _ ≤ g^2*g*1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht' (by decide : 3 ≤ 30)) hg.le).trans hl) (by positivity)
      _ = _ := mul_one _
  have h₃ : t^(-5:ℤ)*‖Y‖ ≤ g^2/t^2 := by
    rw [show (-5:ℤ) = -↑(5:ℕ) by decide,zpow_neg,zpow_natCast,inv_mul_le_iff₀ (by positivity)]
    refine hy.trans ?_
    have h₀ : K/200 ≤ t^3 := (div_le_self hk (by norm_num : (1:ℝ) ≤ 200)).trans
      (hk'.trans (le_self_pow₀ ht' (by decide)))
    refine (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans_eq ?_
    field_simp; ring
  have h₄ := mul_le_mul_of_nonneg_right hu (div_nonneg (sq_nonneg g) (sq_nonneg t))
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]


open TwoLoop.Return.Difference.Fourth (Estimate)
open TwoLoop.Return.Difference

theorem fourth_combined {X : Bloc →ₗ[ℝ] (I → ℝ)} {D U : ℝ} (hσ : 0 < σ)
    (hg : 0 < g) (ht : 50 ≤ t) (hk : 0 ≤ K) (hk' : K ≤ t)
    (hi : 1 ≤ (2*g)*t^50) (hl : g*t^30 ≤ 1) (ha : |a| ≤ t^(-79:ℤ))
    (hb : |b| ≤ K*(g^2)^2) (hy : ‖Y‖ ≤ K/200*g^2) (hu : D+3 ≤ U)
    (h₀ : Estimate (X (1,0,0,0)) (σ^2*(g^2*(D/t^2))))
    (h₁ : Estimate (X (0,1,0,0)) (σ^2*t^(-30:ℤ)))
    (h₂ : Estimate (X (0,0,g,0)) (σ^2*(1/50)))
    (h₃ : ∀ u, Estimate (X (0,0,0,u)) (σ^2*(t^(-5:ℤ)*‖u‖))) (x : Bloc) :
    firstFourth X σ (translate Y (Tangent.Match.trial a b g x)) ≤
      U*g*(|x.1| * (g/t^2)) + 1/50*expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
  have he : (1,a,b,Y) = (1,0,0,0) + a • (0,1,0,0) + (b/g) • ((0,0,g,0) : Bloc)
      + (0,0,0,Y) := by
    simp [Prod.smul_mk,hg.ne']
  have h₄ : Estimate (X (1,a,b,Y)) (σ^2*(U*g*(g/t^2))) := by
    rw [he,map_add,map_add,map_add,map_smul,map_smul]
    refine ((((h₀.add (h₁.scale a)).add (h₂.scale (b/g))).add (h₃ Y))).weaken ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (price_slope hg ht hk hk' hi hl ha hb hy hu) (sq_nonneg _))
  have hs : translate Y (Tangent.Match.trial a b g x) =
      x.1 • (1,a,b,Y) + x.2.1 • (0,1,0,0) + x.2.2.1 • (0,0,g,0) +
      (0,0,0,x.2.2.2) := by
    simp [translate,Tangent.Match.trial,Prod.smul_mk,mul_comm]
  rw [hs]
  apply firstFourth_le hσ
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul]
  refine ((((h₄.scale x.1).add (h₁.scale x.2.1)).add (h₂.scale x.2.2.1)).add (h₃ x.2.2.2)).weaken ?_
  have h₅ (n : ℕ) (hn : 1 ≤ n) : t^(-(n:ℤ)) ≤ 1/50 := by
    rw [zpow_neg,zpow_natCast,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (ht.trans (le_self_pow₀ (by linarith) (by omega : n ≠ 0)))
  have h₆ : t^(-30:ℤ) ≤ 1/50 := h₅ 30 (by decide)
  have h₇ : t^(-5:ℤ) ≤ 1/50 := h₅ 5 (by decide)
  rw [Tangent.expense,abs_of_nonneg (norm_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left h₆ (mul_nonneg (abs_nonneg x.2.1) (sq_nonneg σ)),
    mul_le_mul_of_nonneg_left h₇ (mul_nonneg (norm_nonneg x.2.2.2) (sq_nonneg σ))]

end ShapeGauges
end Critical.Shield.Method.Vary
end
