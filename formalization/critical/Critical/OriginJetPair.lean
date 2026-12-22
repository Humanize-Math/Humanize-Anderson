import Critical.OriginMassShift

/-! Second differences of the derivative against the lifted wave.
The affine and quadratic Gaussian terms are retained individually. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
variable {X Y U V : Z → Op}
local notation "μ" => (P : Measure Z)

def pairDelta (k : I) (T L : Op) :=
  secondPair (Outer.Modulation.shift (-k)) (Outer.Modulation.shift k) T L (e k) (e (-k))

theorem pairDelta_apply (k : I) (T L : Op) :
    pairDelta k T L = ⟪T (e (-k)),L (e (-k))⟫_ℂ -
      2*⟪T (e 0),L (e 0)⟫_ℂ + ⟪T (e k),L (e k)⟫_ℂ := by
  simp only [pairDelta,secondPair,shift_apply,neg_add_cancel,add_neg_cancel,add_zero]

theorem pair_price (hx : ShiftTests P X k r C) (hy : ShiftTests P Y (-k) r D) :
    Majorized P (fun z => pairDelta k (X z) (Y z)) (4*r^2*C*D) := by
  unfold ShiftTests at hy
  rw [neg_neg] at hy
  exact hx.cost hy (shift_dual k)

theorem clean (hU : ∀ z, Outer.Modulation.bracket (Outer.Modulation.shift (-k)) (U z) = 0)
    (hX : ShiftTests P X k r C) (hr : 0 ≤ r) (hd : 0 ≤ D) :
    ShiftTests P (fun z => (if ‖U z‖ ≤ D then U z else 0)*X z) k r (4*(D*C)) := by
  apply hX.left _ hr hd
  intro z
  split
  next hz =>
    refine ⟨hz,?_,?_⟩
    · rw [hU,norm_zero]; positivity
    · rw [double,hU,Outer.Modulation.bracket,zero_mul,mul_zero,sub_zero,norm_zero]; positivity
  next =>
    constructor <;> simp only [double,Outer.Modulation.bracket,zero_mul,mul_zero,sub_zero,norm_zero] <;> positivity

def defectDelta (k : I) (D B X : Op) :=
  (pairDelta k (D*(1+X)) (1+X)).re - 2*(pairDelta k (D*B) 1).re

theorem pairDelta_free (k : I) (D : Op) (hc : Outer.Modulation.bracket (Outer.Modulation.shift (-k)) D = 0) :
    pairDelta k D 1 = 0 := by
  rw [pairDelta,second_pair (shift_dual k)]
  simp [double,hc,bracket_one,show ∀ x : Op, Outer.Modulation.bracket x 0 = 0 by
    intro x; simp [Outer.Modulation.bracket]]

theorem defect_delta (k : I) (D B X : Op) (hc : Outer.Modulation.bracket (Outer.Modulation.shift (-k)) D = 0)
    (hd : ∀ f g : H, ⟪D f,g⟫_ℂ = ⟪f,D g⟫_ℂ) :
    defectDelta k D B X = 2*(pairDelta k D (X-B)).re + (pairDelta k (D*X) X).re := by
  have he (f g : H) : (⟪D f,g⟫_ℂ).re = (⟪D g,f⟫_ℂ).re := by
    rw [hd,← inner_conj_symm,Complex.conj_re]
  have h₀ := congrArg Complex.re (pairDelta_free k D hc)
  have hx (j) : (⟪D (X (e j)),e j⟫_ℂ).re = (⟪D (e j),X (e j)⟫_ℂ).re := he _ _
  have hb (j) : (⟪D (B (e j)),e j⟫_ℂ).re = (⟪D (e j),B (e j)⟫_ℂ).re := he _ _
  simp only [defectDelta,pairDelta_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    map_add,inner_add_left,inner_add_right,inner_sub_right,two_mul,Complex.sub_re,
    Complex.add_re,Complex.zero_re,hx,hb] at h₀ ⊢
  linarith only [h₀]

theorem quadratic_delta (k : I) (D B X : Op) (hd : ∀ f g : H, ⟪D f,g⟫_ℂ = ⟪f,D g⟫_ℂ) :
    (pairDelta k (D*X) X).re = (pairDelta k (D*(X-B)) (X-B)).re +
      2*(pairDelta k (D*B) X).re - (pairDelta k (D*B) B).re := by
  have hx (j) : (⟪D (X (e j)),B (e j)⟫_ℂ).re = (⟪D (B (e j)),X (e j)⟫_ℂ).re := by
    rw [hd,← inner_conj_symm,Complex.conj_re]
  simp only [pairDelta_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    map_sub,inner_sub_left,inner_sub_right,two_mul,Complex.sub_re,Complex.add_re,hx]
  ring

theorem pair_rough (k : I) (D X : Op) (hx : ‖X‖ ≤ C) :
    |(pairDelta k (D*X) X).re| ≤ 4*C^2*‖D‖ := by
  have hc := (norm_nonneg _).trans hx
  have hl (j) : |(⟪D (X (e j)),X (e j)⟫_ℂ).re| ≤ ‖D‖*C*C := by
    have hh := X.le_of_opNorm_le hx (e j)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at hh
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
        hh (norm_nonneg _) (by positivity)))
  simp only [pairDelta_apply,ContinuousLinearMap.mul_apply,two_mul,Complex.sub_re,Complex.add_re]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hl (-k)),abs_le.mp (hl 0),abs_le.mp (hl k)]

end Critical.Shield.Method.Vary.Gauge.Shot
