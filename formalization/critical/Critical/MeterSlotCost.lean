import Critical.ClockProfileInterface
import Critical.MeterSlotGain

/-! The two uses of scale in the slot estimate can be separated.
Only the small change enters the height estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance meterGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 220000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {x H K A B κ γ N M : ℝ} {n : ℕ}

omit [IsProbabilityMeasure μ] in
theorem SlotBound.bounded (h : SlotBound μ V x n (slotSize N)) (hN : 1 ≤ N) :
    SlotBound μ V x n 1 := by
  have hp := tiny_pos (zero_lt_one.trans_le hN)
  have he : slotSize N ≤ 1 := pow_le_one₀ hp.le (tiny_small hN)
  exact ⟨zero_le_one,h.meas,fun u => (h.bound u).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he (by positivity)))⟩

theorem SlotBound.small_change (h : SlotBound μ V x n (slotSize N))
    (d : SlotBound μ D x n H) (hn : 0 < n) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hd : Changes μ D V x n (M^(-6:ℝ))) :
    Height (n := n) x (replaceCost n 1 1 * tiny M^3072)
      (fun z => tensor μ D x z - tensor μ V x z) := by
  have hp := zero_lt_one.trans_le hM
  have ht := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hc := (h.bounded hN).difference d.meas hn (by positivity : 0 ≤ tiny M^3072)
    (pow_le_one₀ ht.le (tiny_small hM)) hd
  rw [show replaceCost n 1 1 * tiny M^3072 = replaceCost n 1 (tiny M^3072) by
    unfold replaceCost
    simp only [one_pow,mul_one,mul_assoc]]
  exact hc

end Critical.Shield.Alarm.Mass.Force
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance meterProjectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance gainUnitTorusSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 110000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance gainUnitTorusProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


open Return.Difference


variable {U E : Z → UnitTorusOperator}

theorem diff_charge (h : Inputs V D' H x) (h' : Inputs U E H x)
    (hw : ∀ i j, (∫ z, ‖weighted x (direction i j)
      (fun y => tensor μ V x y-tensor μ U x y) z‖) ≤ a) :
    ∀ i j, |diff (mode μ V) i j - diff (mode μ U) i j| ≤ a := by
  intro i j
  change |projected μ V (direction i j)/unit-projected μ U (direction i j)/unit| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  exact (div_le_self (abs_nonneg _) unit_range.1).trans
    ((weight_change (direction i j) h h').trans (hw i j))

end Projection

end Critical.TwoLoop.Physical
