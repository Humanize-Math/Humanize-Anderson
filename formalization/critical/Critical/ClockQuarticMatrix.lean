import Critical.ClockQuarticLift

/-! The finite directional extraction recovers the lifted quadratic form to fourth order. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]



namespace Quartic





def remove (f : Grid 4 → ℝ) (k : Grid 4) :=
  f k - axisValue (matrix (fun i => -f i)) k

def directionCost := 34*(256:ℝ)^2*Real.exp 256

theorem directionCost_pos : 0 < directionCost := by unfold directionCost; positivity

theorem raw_zero (x : ℝ) (z : Fin 1 → UnitTorus) : raw x z 0 = 0 := by
  simp [raw,Projection.rate,squareSum,periodicFrequency,gridPoint,Projection.wave,torusOperatorModeFn]

theorem raw_even (x : ℝ) (z : Fin 1 → UnitTorus) (k : Grid 4) : raw x z (-k) = raw x z k := by
  have he : Projection.wave (-k) (0,z 0) = conj (Projection.wave k (0,z 0)) := by
    simp only [Projection.wave,torusOperatorModeFn_unit_neg,map_mul]
  rw [raw,raw,Projection.rate_neg,he,Complex.conj_re]

theorem matrix_close {f : Grid 4 → ℝ} (h₀ : f 0 = 0)
    (he : ∀ k, f (-k) = f k)
    (D : KineticMatrix) (hd : ∀ i j, D i j = D j i)
    {A : ℝ} (ha : 0 ≤ A) (hf : ∀ i j, |f (direction i j)-axisValue D (direction i j)| ≤ A)
    (i j : Fin 4) : |matrix (fun k => -f k) i j-D i j| ≤ 2*A := by
  have h (i j : Fin 4) :
      |diff (fun k => -f k) i j - diff (bowl D) i j| ≤ A := by
    simp only [diff,h₀,he,bowl_even,bowl_zero,add_self_div_two,neg_zero,zero_sub,neg_neg,
      ← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    unfold bowl
    rw [neg_neg]
    exact (div_le_self (abs_nonneg _) unit_range.1).trans (hf i j)
  have heq : D i j = matrix (bowl D) i j := by rw [bowl_matrix hd]
  rw [heq]
  simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · exact (h i i).trans (by linarith only [ha])
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h i j),abs_le.mp (h i i),abs_le.mp (h j j),ha]

def scale (x : ℝ) (z : Fin 1 → UnitTorus) :=
  (radiusTime x)^2*uvScaledExteriorWeight (Real.exp x) 8 z

theorem scale_nonneg (x : ℝ) (z : Fin 1 → UnitTorus) : 0 ≤ scale x z :=
  mul_nonneg (sq_nonneg _) (zero_le_one.trans (uvScaledExteriorWeight_one_le (Real.exp_pos _) _ _))

theorem exponential (hG : matrixCube G (1/8)) {x : ℝ} (hx : radiusTime x ≤ 2*radiusTime t)
    (k : Grid 4) : Stable.damp ((2:ℝ) • G) k t * Real.exp (Projection.rate k*radiusTime x) ≤ 1 := by
  rw [Stable.damp,← Real.exp_add,Real.exp_le_one_iff]
  have hs : arg ((2:ℝ) • G) (radiusTime t) k = 2*arg G (radiusTime t) k := by
    simp only [arg,matrixForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    simp only [mul_left_comm (radiusTime t) (2:ℝ)]
  rw [hs,Projection.rate,arg]
  linarith only [mul_le_mul_of_nonneg_left (hG.elliptic (periodicFrequency 1 k)).1 (Mass.pos t).le,
    mul_le_mul_of_nonneg_left hx (squareSum_nonneg (periodicFrequency 1 k))]

def price := 136 + 16*directionCost

theorem price_pos : 0 < price := by unfold price; have := directionCost_pos; positivity

theorem raw_bound (hG : matrixCube G (1/8)) {x : ℝ} (hx : radiusTime x ≤ 2*radiusTime t)
    (hu : radiusTime x ≤ 1) (k : Grid 4) (z : Fin 1 → UnitTorus) :
    Stable.damp ((2:ℝ) • G) k t * |remove (raw x z) k| ≤
      price*(1+axisValue G k)^2*scale x z := by
  let s := scale x z
  let H := matrix (fun i => -raw x z i)
  let a := axisValue G k
  let w := Stable.damp ((2:ℝ) • G) k t
  have hs : 0 ≤ s := scale_nonneg _ _
  have hw : 0 < w := Real.exp_pos _
  have ha : 0 ≤ a := form_nonneg hG _
  have hh : w ≤ 1 := (le_mul_of_one_le_right hw.le
    (Real.one_le_exp_iff.mpr (mul_nonneg (Projection.rate_pos k) (Mass.pos x).le))).trans
      (exponential hG hx k)
  obtain ⟨D,hd,h⟩ := weighted x z
  have hd' (i j) : |raw x z (direction i j)-axisValue D (direction i j)| ≤ directionCost*s := by
    have hu' : base (direction i j) ≤ 256 := by
      unfold base
      linarith only [direction_bound i j]
    have hn : 0 ≤ base (direction i j) := squareSum_nonneg _
    have ht : Projection.rate (direction i j)*radiusTime x ≤ 256 :=
      (mul_le_of_le_one_right (Projection.rate_pos _) hu).trans
        (by change base (direction i j)/8 ≤ 256; linarith only [hu',hn])
    refine (h _).trans ?_
    change Real.exp _*(34*base _^2*s) ≤ directionCost*s
    rw [directionCost,mul_right_comm (34*_)]
    rw [mul_comm _ (Real.exp 256)]
    exact mul_le_mul (Real.exp_le_exp.mpr ht)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn hu' 2) (by norm_num)) hs) (by positivity) (Real.exp_pos _).le
  have hc := directionCost_pos
  have hd₀ := matrix_close (raw_zero x z) (raw_even x z) D hd
    (mul_nonneg hc.le hs) hd'
  have he : |axisValue D k-axisValue H k| ≤ 8*(2*(directionCost*s))*a := by
    rw [abs_sub_comm]
    exact axis_change hG (by positivity) hd₀ k
  have h₀ : w * |raw x z k-axisValue D k| ≤ 34*(2*a)^2*s := by
    apply (mul_le_mul_of_nonneg_left (h k) hw.le).trans
    rw [← mul_assoc]
    have hu' : base k ≤ 2*a := by
      unfold base a axisValue
      linarith only [(hG.elliptic (periodicFrequency 1 k)).1]
    exact (mul_le_of_le_one_left (mul_nonneg (by positivity) hs) (exponential hG hx k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (squareSum_nonneg _) hu' 2) (by norm_num)) hs)
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) hh).trans he
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (axisValue D k) _) hw.le).trans ?_
  change w*(|raw x z k-axisValue D k|+|axisValue D k-axisValue H k|) ≤ price*(1+a)^2*s
  unfold price
  linarith only [h₀,h₁,hs,mul_nonneg ha hs,mul_nonneg hc.le hs,
    mul_nonneg hc.le (mul_nonneg ha hs),mul_nonneg hc.le (mul_nonneg (sq_nonneg a) hs)]

end Quartic
end Character
end Critical.TwoLoop.Physical
