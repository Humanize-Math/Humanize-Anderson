import Critical.AnnulusFrozenWidth

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenBlendInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

namespace Blend
variable {e : ℝ} {G H : KineticMatrix}

theorem eq_total (h : (bounds e a).Nonempty) (k : Grid 4) :
    0 ≤ a.ω k - target (width e a) k ∧
    a.ω k - target (width e a) k ≤ 2*width e a*frequency k := by
  obtain ⟨hl,hr⟩ := abs_le.mp ((attained h).2 k)
  unfold target
  constructor <;> linarith only [hl,hr]

theorem squeeze (he : 0 < e) (h : (bounds e a).Nonempty) (k : Grid 4) :
    (1-2*e)*a.ω k ≤ value e a k ∧ value e a k ≤ a.ω k := by
  have hp := product (a:=a) he
  have hf := frequency_nonneg k
  have hw := weight_nonneg e a
  obtain ⟨h₁,h₂⟩ := eq_total h k
  refine ⟨?_,sub_le_self _ (mul_nonneg hw h₁)⟩
  unfold value
  rcases le_total (a.ω k) (1+frequency k) with hh|hh
  · have hl : 1+frequency k ≤ 2*a.ω k := a.lower k
    unfold target
    linarith only [mul_le_mul_of_nonneg_right hh hw,mul_le_mul_of_nonneg_right hp hf,
      mul_le_mul_of_nonneg_left hl he.le,he]
  linarith only [mul_le_mul_of_nonneg_left h₂ hw,mul_le_mul_of_nonneg_right hp hf,
    mul_le_mul_of_nonneg_left hh he.le,he]

open Classical in
def choose (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) : HeatSymbol :=
  if h : (bounds (δ/64) a).Nonempty then
    { ω := value (δ/64) a
      lower := by
        intro k
        have he : 0 < δ/64 := by positivity
        have hf := frequency_nonneg k
        have hw := weight_nonneg (δ/64) a
        rcases hw.eq_or_lt with hz|hz
        · rw [value,← hz,zero_mul,sub_zero]
          exact a.lower k
        have hh : width (δ/64) a ≤ 1/2 := by linarith only [narrow he hz,hu]
        have hl : 1+frequency k ≤ 2*target (width (δ/64) a) k := by
          unfold target
          linarith only [mul_le_mul_of_nonneg_right hh hf]
        have hp := mul_le_mul_of_nonneg_right (weight_upper he h) (eq_total h k).1
        change 1 + frequency k ≤ 2 * value (δ/64) a k
        unfold value
        linarith only [hl,hp]
      upper := fun k => (squeeze (by positivity) h k).2.trans (a.upper k) }
  else a

theorem choose_eq (hd : 0 < δ) (hu : δ ≤ 1/8) (h : (bounds (δ/64) a).Nonempty) :
    (choose hd hu a).ω = value (δ/64) a := by rw [choose,dif_pos h]

theorem sector (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) (k : Grid 4) :
    (1-δ/32)*a.ω k ≤ (choose hd hu a).ω k ∧ (choose hd hu a).ω k ≤ a.ω k := by
  by_cases h : (bounds (δ/64) a).Nonempty
  · rw [choose_eq hd hu h,show δ/32 = 2*(δ/64) by ring]
    exact squeeze (by positivity) h k
  rw [choose,dif_neg h]
  exact ⟨mul_le_of_le_one_left (a.pos k).le (by linarith only [hd]),le_rfl⟩

theorem locked (hd : 0 < δ) (hu : δ ≤ 1/8)
    (h : ∀ k, |a.ω k - (1+frequency k)| ≤ δ/64 * frequency k) (k : Grid 4) :
    (choose hd hu a).ω k = target (δ/64) k := by
  have hn : (bounds (δ/64) a).Nonempty := ⟨_,le_rfl,h⟩
  have hh : width (δ/64) a = δ/64 :=
    le_antisymm (csInf_le (bounded _ _) ⟨le_rfl,h⟩) (attained hn).1
  rw [choose_eq hd hu hn,value,weight,hh,div_self (by positivity),
    show max (0:ℝ) (2-1) = 1 by norm_num]
  ring

end Blend

end Critical.Shield.Frozen

