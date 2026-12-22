import Critical.TangentThirdRouting


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextResonanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Only stationarity of the ordinary slots is used. There is no
translation-invariance requirement on the moving tangent, its truncations
or its noise directions. A product always contains an unmarked factor. -/

variable {μ} {V : Channels Ω}

structure Balanced (μ : Measure Ω) (V : Channels Ω) : Prop where
  one : ∀ i j, i ≠ j → avg μ (V i j).value = 0
  two : ∀ i j k l, i+k ≠ j+l → pair μ (V i j).value (V k l).value = 0
  three : ∀ i j k l p q, i+k+p ≠ j+l+q →
    triple μ (V i j).value (V k l).value (V p q).value = 0

def resonance (k : I) : Finset I := {0,k,-k}

theorem Balanced.low (h : Balanced μ V) {k : I} (hk : k ≠ 0) : lowerOrders μ V k = 0 := by
  simp only [lowerOrders,h.one k 0 hk,h.one 0 k hk.symm,
    h.two 0 0 0 k (by simpa only [zero_add] using hk.symm),
    h.two 0 0 k 0 (by simpa only [zero_add] using hk),mul_zero,zero_mul,add_zero]

def fourthRoute (μ : Measure Ω) (V : Channels Ω) (k l : I) :=
  d4 μ (V 0 k) (V k 0) (V 0 l) (V l 0) +
  d4 μ (V 0 0) (V k 0) (V 0 l) (V l k) +
  d4 μ (V 0 0) (V 0 k) (V k l) (V l 0)

def splitRoute (μ : Measure Ω) (V : Channels Ω) (k l : I) :=
  thirdSource μ V k l - fourthRoute μ V k l

theorem Balanced.collapse (h : Balanced μ V) (i j k l p q r s : I)
    (hz : p ≠ q) (hw : r ≠ s)
    (hx : i+k+p ≠ j+l+q) (hy : i+k+r ≠ j+l+s)
    (ha : i+p ≠ j+q) (hb : i+r ≠ j+s) (hc : k+p ≠ l+q) (hd : k+r ≠ l+s) :
    ordinary μ (V i j) (V k l) (V p q) (V r s) = d4 μ (V i j) (V k l) (V p q) (V r s) := by
  simp only [ordinary,h.one _ _ hz,h.one _ _ hw,h.three _ _ _ _ _ _ hx,
    h.three _ _ _ _ _ _ hy,h.two _ _ _ _ ha,h.two _ _ _ _ hb,h.two _ _ _ _ hc,
    h.two _ _ _ _ hd,mul_zero,zero_mul,add_zero]

theorem Balanced.off (h : Balanced μ V) {k l : I} (hl : l ∉ resonance k) :
    splitRoute μ V k l = 0 := by
  simp only [resonance,Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  obtain ⟨hl,hd,hs⟩ := hl
  have ha : k + l ≠ 0 := fun e => hs (eq_neg_of_add_eq_zero_right e)
  have he : l + k ≠ 0 := by rw [add_comm];exact ha
  unfold splitRoute fourthRoute
  rw [third_source,h.collapse 0 k k 0 0 l l 0,h.collapse 0 0 k 0 0 l l k,
    h.collapse 0 0 0 k k l l 0,sub_self] <;>
    simp [hl,hd,Ne.symm hd,Ne.symm hl,ha,he,ha.symm,he.symm]

end Critical.Tangent.Cubic
