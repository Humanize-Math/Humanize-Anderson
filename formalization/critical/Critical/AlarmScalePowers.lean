import Critical.AlarmScalePoints
import Critical.AlarmScaleExponent

/-! Accounting for one differentiated slot and one rare jump.
The constants can be fixed before taking the large-length limit. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance scalePowersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {x H K A B κ γ N : ℝ} {n : ℕ}

theorem Spread.diff {Y Y' : Ends (Fin n) → ℂ}
    (h : Spread κ (Real.exp x) K Y) (h' : Spread κ (Real.exp x) K Y') :
    Spread κ (Real.exp x) (K+K) (fun z => Y z-Y' z) := by
  intro z i j
  rw [add_div,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h z i j) (h' z i j))

def slotSize (N : ℝ) := tiny N^255
def principalPrice (N : ℝ) (n : ℕ) := tiny N^(quota n+1)
def jumpPrice (N : ℝ) (n : ℕ) := tiny N^(quota n+1+512)

theorem SlotBound.main (h : SlotBound μ V x n (slotSize N))
    (d : SlotBound μ D x n (B*(slotSize N)^2)) (hn : 0 < n) (i : Fin n) :
    Height x ((cumulantWeightSum (Fin n)*B)*tiny N^(255*(n+1)))
      (physicalHeatCumulant μ (peeling x) (vary V D i)) := by
  have he : n+1 = 2+(n-1) := by omega
  rw [he,pow_mul,pow_add,mul_assoc,← mul_assoc B]
  exact h.production d i

theorem SlotBound.jump (h : SlotBound μ V x n (slotSize N))
    (d : SlotBound μ D x n (slotSize N)) (hn : 0 < n) (hN : 1 ≤ N)
    (hd : Changes μ D V x n (N^(-6:ℝ))) :
    Height (n := n) x (replaceCost n 1 1 * tiny N^3072)
      (fun z => tensor μ D x z - tensor μ V x z) := by
  have hp := zero_lt_one.trans_le hN
  have ht := tiny_pos hp
  have hs : slotSize N ≤ 1 := pow_le_one₀ ht.le (tiny_small hN)
  rw [← tiny_3072 hp] at hd
  have hc := h.difference d.meas hn (by positivity : 0 ≤ tiny N^3072)
    (pow_le_pow_of_le_one ht.le (tiny_small hN) (by decide : (255:ℕ) ≤ 3072)) hd
  have hz : replaceCost n (slotSize N) (tiny N^3072) ≤ replaceCost n 1 1 * tiny N^3072 := by
    unfold replaceCost
    rw [one_pow,one_mul,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h.positive hs))
      (cumulantWeightSum_nonneg _)) (by positivity)
  intro z
  exact (hc z).trans (div_le_div_of_nonneg_right hz (by positivity))

structure Prices (n : ℕ) (N H B K A κ γ : ℝ) : Prop where
  start : ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator} {x : ℝ},
    Spread κ (Real.exp x) K (tensor (I := Fin n) μ V x) →
    Height x (H*tiny N^(255*(n+1))) (tensor (I := Fin n) μ V x) →
    loadAt μ V n x ≤ principalPrice N n * scaling n x
  active : ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V D : Z → UnitTorusOperator} {x : ℝ},
    SlotBound μ V x n (slotSize N) → SlotBound μ D x n (B*(slotSize N)^2) →
    (∀ i : Fin n, Spread γ (Real.exp x) A (physicalHeatCumulant μ (peeling x) (vary V D i))) →
    Production μ V D n x (principalPrice N n)
  insert : ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V D : Z → UnitTorusOperator} {x : ℝ},
    Spread κ (Real.exp x) K (tensor (I := Fin n) μ V x) →
    Spread κ (Real.exp x) K (tensor (I := Fin n) μ D x) →
    SlotBound μ V x n (slotSize N) → SlotBound μ D x n (slotSize N) →
    Changes μ D V x n (N^(-6:ℝ)) →
    rangeAt μ D V n x ≤ jumpPrice N n * scaling n x

theorem prices (hK : 0 ≤ K) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : 0 < κ) (hg : 0 < γ) (hn : 3 ≤ n) (hu : n ≤ 4) :
    ∀ᶠ N in atTop, Prices n N H B K A κ γ := by
  have hp : quota n + 1 + 5 ≤ 255*(n+1) := by unfold quota; omega
  have hq : 255*(n+1) ≤ 3072 := by omega
  have hr : quota n + 1 + 512 + 5 ≤ 3072 := by unfold quota; omega
  have hn' : 0 < n := by omega
  have hl : 2 ≤ n := by omega
  filter_upwards [eventually_ge_atTop (1:ℝ),Spread.weighted hK hH hk hl hu hp hq,
    Spread.weighted hA (mul_nonneg (cumulantWeightSum_nonneg (Fin n)) hB) hg hl hu hp hq,
    Spread.weighted (add_nonneg hK hK) (replaceCost_nonneg n zero_le_one zero_le_one)
      hk hl hu hr le_rfl] with N hN h₁ h₂ h₃
  constructor
  · intro Z _ μ _ V x h s
    exact h₁ h s
  · intro Z _ μ _ V D x h d s i
    exact h₂ (s i) (h.main d hn' i)
  · intro Z _ μ _ V D x s s' h d j
    exact h₃ (s'.diff s) (h.jump d hn' hN j)

end Critical.Shield.Alarm.Mass.Force
