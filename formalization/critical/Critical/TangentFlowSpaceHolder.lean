import Critical.TangentFlowSpaceCosts


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceHolderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceHolderProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Tangent.Even
namespace Moments
variable {X Y Z W : Random Ω} {D : ℝ} {m : ℕ}

theorem product (h : Capped μ (2*n) X A) (k : Capped μ (2*n) Y B) :
    Capped μ n (X*Y) (A*B) := by
  obtain ⟨f,hf,hu⟩ := h
  obtain ⟨g,hg,hv⟩ := k
  refine ⟨f*g,⟨mul_nonneg hf.pos hg.pos,hf.measured.mul hg.measured,?_⟩,?_⟩
  · haveI ht : ENNReal.HolderTriple ((2*n:ℕ):ℝ≥0∞) ((2*n:ℕ):ℝ≥0∞) (n:ℝ≥0∞) := by
      constructor
      rw [Nat.cast_mul,Nat.cast_ofNat,ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
        ← add_mul,← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
    rw [ENNReal.ofReal_mul hf.pos]
    exact (eLpNorm_smul_le_mul_eLpNorm (hpqr := ht) hg.measured hf.measured).trans
      (mul_le_mul hf.upper hg.upper bot_le bot_le)
  filter_upwards [hu,hv] with z hx hy
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

variable [IsProbabilityMeasure μ]

theorem limit (h : Capped μ n X A) (hm : m ≤ n) : Capped μ m X A :=
  ⟨_,h.choose_spec.1.limit hm,h.choose_spec.2⟩

theorem avg_le (h : Capped μ n X A) (hn : n ≠ 0) : ‖avg μ X‖ ≤ A := h.mean hn

theorem pair_le (h : Capped μ 2 X A) (k : Capped μ 2 Y B) :
    ‖pair μ X Y‖ ≤ 2*A*B := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (avg_le (product (n:=1) h k) (by decide)) (mul_le_mul
    (avg_le h (by decide)) (avg_le k (by decide)) (norm_nonneg _) h.pos)).trans_eq (by ring)

theorem triple_le (h : Capped μ 2 X A) (k : Capped μ 2 Y B)
    (l : Capped μ 2 Z C) (m : Capped μ 2 (Y*Z) (B*C)) :
    ‖triple μ X Y Z‖ ≤ 6*A*B*C := by
  rw [show triple μ X Y Z =
    pair μ X (Y*Z) - pair μ X Y*avg μ Z - pair μ X Z*avg μ Y by
      rw [pair_product];ring]
  have ha := h.pos
  have hb := k.pos
  have hc := l.pos
  have h₁ : ‖pair μ X Y*avg μ Z‖ ≤ 2*A*B*C := by
    rw [norm_mul]
    exact mul_le_mul (pair_le h k) (avg_le l (by decide)) (norm_nonneg _) (by positivity)
  have h₂ : ‖pair μ X Z*avg μ Y‖ ≤ 2*A*C*B := by
    rw [norm_mul]
    exact mul_le_mul (pair_le h l) (avg_le k (by decide)) (norm_nonneg _) (by positivity)
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (pair_le h m) h₁)) h₂)).trans_eq (by ring)

theorem triple4 (h : Capped μ 4 X A) (k : Capped μ 4 Y B) (l : Capped μ 4 Z C) :
    ‖triple μ X Y Z‖ ≤ 6*A*B*C :=
  triple_le (limit h (by decide)) (limit k (by decide)) (limit l (by decide))
    (product (n:=2) k l)

theorem four_le (h : Capped μ 4 X A) (k : Capped μ 4 Y B)
    (l : Capped μ 4 Z C) (m : Capped μ 4 W D) :
    ‖fourth μ X Y Z W‖ ≤ 26*A*B*C*D := by
  have ha := h.pos
  have hb := k.pos
  have hc := l.pos
  have hd := m.pos
  have hx := limit h (by decide : 2 ≤ 4)
  have hy := limit k (by decide : 2 ≤ 4)
  have hz := limit l (by decide : 2 ≤ 4)
  have hw := limit m (by decide : 2 ≤ 4)
  have he : ‖triple μ X Y (Z*W)‖ ≤ 6*(C*D)*A*B := by
    rw [triple_tail,triple_swap]
    exact triple_le (product (n:=2) l m) hx hy (product (n:=2) h k)
  have h₁ : ‖triple μ X Y Z*avg μ W‖ ≤ 6*A*B*C*D := by
    rw [norm_mul]
    exact mul_le_mul (triple4 h k l) (avg_le m (by decide)) (norm_nonneg _) (by positivity)
  have h₂ : ‖triple μ X Y W*avg μ Z‖ ≤ 6*A*B*D*C := by
    rw [norm_mul]
    exact mul_le_mul (triple4 h k m) (avg_le l (by decide)) (norm_nonneg _) (by positivity)
  have h₃ : ‖pair μ X Z * pair μ Y W‖ ≤ 2*A*C*(2*B*D) := by
    rw [norm_mul]
    exact mul_le_mul (pair_le hx hz) (pair_le hy hw) (norm_nonneg _) (by positivity)
  have h₄ : ‖pair μ X W * pair μ Y Z‖ ≤ 2*A*D*(2*B*C) := by
    rw [norm_mul]
    exact mul_le_mul (pair_le hx hw) (pair_le hy hz) (norm_nonneg _) (by positivity)
  rw [show fourth μ X Y Z W =
    triple μ X Y (Z*W) - triple μ X Y Z*avg μ W - triple μ X Y W*avg μ Z -
      pair μ X Z * pair μ Y W - pair μ X W * pair μ Y Z by rw [triple_product];ring]
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add he h₁)) h₂))
    h₃)) h₄)).trans_eq (by ring)

end Moments
end Warm

end Critical.Tangent.Cubic
