import Critical.TensorMatrix
import Critical.MaskScores

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

namespace Blend

def bounds (e : ℝ) (a : HeatSymbol) :=
  {u : ℝ | e ≤ u ∧ ∀ k, |a.ω k - (1+frequency k)| ≤ u*frequency k}

def width (e : ℝ) (a : HeatSymbol) := sInf (bounds e a)
def weight (e : ℝ) (a : HeatSymbol) := max 0 (2-width e a/e)
def target (r : ℝ) (k : Grid 4) := 1+(1-r)*frequency k
def value (e : ℝ) (a : HeatSymbol) (k : Grid 4) :=
  a.ω k - weight e a*(a.ω k - target (width e a) k)

variable {e : ℝ} {G H : KineticMatrix}

theorem frequency_nonneg (k : Grid 4) : 0 ≤ frequency k := by
  change 0 ≤ squareSum _
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bounded (e : ℝ) (a : HeatSymbol) : BddBelow (bounds e a) :=
  ⟨e,fun _ h => h.1⟩

theorem attained (h : (bounds e a).Nonempty) : width e a ∈ bounds e a := by
  have hc : IsClosed (bounds e a) := by
    simp only [bounds,setOf_and,setOf_forall]
    exact (isClosed_le continuous_const continuous_id).inter <|
      isClosed_iInter fun k => isClosed_le continuous_const (continuous_id.mul continuous_const)
  exact hc.csInf_mem h (bounded _ _)

theorem at_matrix (hG : matrixCube G (1/8)) (he : e ≤ 1/2) :
    (bounds e (matrixHeat G hG)).Nonempty :=
  ⟨1/2,he,fun k => by
    change |matrixSymbol G k - (1+frequency k)| ≤ _
    simpa only [show (4:ℝ)*(1/8)=1/2 by norm_num] using hG.bound (by norm_num) k⟩

theorem width_le (h : (bounds e b).Nonempty)
    (he : 0 ≤ ε) (hd : ∀ k, |a.ω k - b.ω k| ≤ ε*frequency k) :
    width e a ≤ width e b + ε := by
  obtain ⟨h₁,h₂⟩ := attained h
  refine csInf_le (bounded _ _) ⟨by linarith only [h₁,he],?_⟩
  intro k
  rw [add_comm (width e b),add_mul]
  exact (abs_sub_le _ (b.ω k) _).trans (add_le_add (hd k) (h₂ k))

theorem weight_nonneg (e : ℝ) (a : HeatSymbol) : 0 ≤ weight e a := le_max_left _ _

theorem weight_upper (he : 0 < e) (h : (bounds e a).Nonempty) : weight e a ≤ 1 :=
  max_le zero_le_one (by
    have hr : 1 ≤ width e a/e := (one_le_div he).mpr (attained h).1
    linarith only [hr])

theorem narrow (he : 0 < e) (h : 0 < weight e a) : width e a < 2*e := by
  rcases lt_max_iff.mp h with h'|h'
  · exact (lt_irrefl _ h').elim
  exact (div_lt_iff₀ he).mp (by linarith only [h'])

theorem product (he : 0 < e) : weight e a * width e a ≤ e := by
  rcases le_total (2 - width e a/e) 0 with h|h
  · rw [weight,max_eq_left h,zero_mul]
    exact he.le
  rw [weight,max_eq_right h]
  apply le_of_mul_le_mul_left _ he
  rw [←mul_assoc,mul_sub,mul_div_cancel₀ _ he.ne']
  nlinarith only [sq_nonneg (e-width e a)]

end Blend

end Critical.Shield.Frozen

