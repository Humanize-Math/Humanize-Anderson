import PaperAlignment.ShapeReadNoise
import PaperAlignment.ShapeSolvePhysical
import PaperAlignment.ShapeChordFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segPairedStart : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem small_compensation (hg : 0 < g) (ht : 4 ≤ t) (hk : 0 ≤ K) (hk' : K ≤ t)
    (hi : 1 ≤ (2*g)*t^50) (hl : g*t^30 ≤ 1) (ha : |a| ≤ t^(-79:ℤ))
    (hb : |b| ≤ K*(g^2)^2) (hy : ‖Y‖ ≤ K/200*g^2) :
    |a| ≤ g/t^2 ∧ |b|/(2*g) ≤ g/t^2 ∧ ‖Y‖ ≤ g/t^2 := by
  have ht' : 1 ≤ t := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have hg₁ : g ≤ 1 := (le_mul_of_one_le_right hg.le (one_le_pow₀ ht')).trans hl
  have hp : K*g^2 ≤ g/t^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ t*g^2*t^2 := by gcongr
      _ = g*(g*t^3) := by ring
      _ ≤ g*1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht' (by decide : 3 ≤ 30)) hg.le).trans hl) hg.le
      _ = g := by ring
  refine ⟨ha.trans ?_,?_,hy.trans ((mul_le_mul_of_nonneg_right
    (div_le_self hk (by norm_num : (1:ℝ) ≤ 200)) (sq_nonneg _)).trans hp)⟩
  · rw [le_div_iff₀ (by positivity)]
    have hn : t^(-79:ℤ)*t^2 = (t^77)⁻¹ := by
      rw [show (-79:ℤ) = -↑(79:ℕ) by decide,zpow_neg,zpow_natCast,
        show t^79=t^77*t^2 by ring]
      field_simp; ring
    rw [hn,inv_le_iff_one_le_mul₀ (by positivity)]
    refine hi.trans ?_
    have he : 2*t^50 ≤ t^77 := by
      refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t) (by positivity : 0 ≤ t^50)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ ht' (by decide)
    linarith only [mul_le_mul_of_nonneg_left he hg.le]
  · rw [div_le_iff₀ (by positivity)]
    refine hb.trans ?_
    rw [sq (g^2),← mul_assoc]
    exact mul_le_mul hp ((pow_le_of_le_one hg.le hg₁ (by decide : 2 ≠ 0)).trans
      (by linarith only [hg])) (sq_nonneg _) (by positivity)

def initialRate (R : ℝ) :=
  max 1 (max |graphPrice R+1| (max |R*R+1| |Outer.Start.pairPrice R R+1|))

theorem start_size (p : Tangent.Budget) (x : Bloc) (hp : p.g = g)
    (hs : 0 < σ) (hg : 0 < g) (hm : 0 ≤ M) (ha : |a| ≤ M)
    (hb : |b|/(2*g) ≤ M) (hy : ‖Y‖ ≤ M) (hc : 16*initialRate R ≤ C) :
    let X := ShapeSolve.test p a b Y x
    let v := directionAt σ g X
    4*((graphPrice R+1)*‖kinetic v.2.1‖ + (|σ^2*v.2.1.1| * (R*R+1)
        + |v.2.1.2.1| * (Outer.Start.pairPrice R R+1) + |X.1| * ((Outer.Start.pairPrice R R+1)*M))) ≤
      C * Readings.size M x := by
  intro X v
  let Z := Readings.size M x
  have he : Z = |x.1| *M + (|x.2.1|+|x.2.2.1|+‖x.2.2.2‖) := by
    unfold Z; rw [Readings.size,Tangent.expense,abs_norm]
  have hz : 0 ≤ Z := by rw [he]; positivity
  have hu : 0 ≤ |x.1| * M := by positivity
  have hs₁ : ‖kinetic v.2.1‖ ≤ Z := by
    change ‖x.1 • Y + x.2.2.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [he,mul_le_mul_of_nonneg_left hy (abs_nonneg x.1),abs_nonneg x.2.1,abs_nonneg x.2.2.1]
  have hs₂ : |σ^2*v.2.1.1| ≤ Z := by
    change |σ^2*((x.1*a+x.2.1)/σ^2)| ≤ _
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [he,mul_le_mul_of_nonneg_left ha (abs_nonneg x.1),norm_nonneg x.2.2.2,abs_nonneg x.2.2.1]
  have hs₃ : |v.2.1.2.1| ≤ Z := by
    change |(x.1*b+p.g*x.2.2.1)/(2*g)| ≤ _
    rw [hp,abs_div,abs_of_pos (by positivity : 0 < 2*g)]
    refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
    rw [add_div,abs_mul,abs_mul,abs_of_pos hg,mul_div_assoc,
      show g*|x.2.2.1|/(2*g) = |x.2.2.1|/2 by field_simp; ring]
    linarith only [he,mul_le_mul_of_nonneg_left hb (abs_nonneg x.1),norm_nonneg x.2.2.2,
      abs_nonneg x.2.1,abs_nonneg x.2.2.1]
  have hs₄ : |X.1| *M ≤ Z := by
    change |x.1| *M ≤ _
    linarith only [he,norm_nonneg x.2.2.2,abs_nonneg x.2.1,abs_nonneg x.2.2.1]
  have hD : 0 ≤ initialRate R := zero_le_one.trans (le_max_left _ _)
  have h₁ : graphPrice R+1 ≤ initialRate R :=
    (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : R*R+1 ≤ initialRate R :=
    (le_abs_self _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₃ : Outer.Start.pairPrice R R+1 ≤ initialRate R :=
    (le_abs_self _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  rw [mul_comm |σ^2*v.2.1.1|,mul_comm |v.2.1.2.1|,mul_left_comm |X.1|]
  linarith only [mul_le_mul h₁ hs₁ (norm_nonneg _) hD,
    mul_le_mul h₂ hs₂ (abs_nonneg _) hD,mul_le_mul h₃ hs₃ (abs_nonneg _) hD,
    mul_le_mul h₃ hs₄ hu hD,mul_le_mul_of_nonneg_right hc hz]

end ShapeGauges
end Critical.Shield.Method.Vary
end
