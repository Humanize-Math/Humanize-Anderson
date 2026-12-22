import PaperAlignment.PrefixThermalPoints
import Critical.AlarmScaleLp
import Critical.AlarmScalePowers

/-! Read a smoothed operator as an endpoint sample and estimate the individual rows in Lp. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthPriceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {n : ℕ} {V D : Z → UnitTorusOperator} {x H K A b c : ℝ}

theorem slot_raw_σ (V : UnitTorusOperator)
    (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x : ℝ) (u v : UnitTorus) :
    ‖physicalHeatSmoothedKernel (short_time x) V (u,v)‖ =
      |OffBall.Source.raw (short_time x) V (u,v)| := by
  have he := physicalHeatSmoothedKernel_real_of_conjugation (short_time x) V hr u v
  rw [← he,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem slot_meas_σ (hm : ∀ f, Measurable fun z => V z f) (x : ℝ) (u : Pair) :
    Measurable (windowSlot_σ V x u) :=
  by
    have hc : Continuous (fun v : UnitTorusL2 => ⟪physicalHeatVector (short_time x) u.1,v⟫_ℂ) :=
      continuous_const.inner continuous_id
    exact hc.measurable.comp (hm (physicalHeatVector (short_time x) u.2))

theorem row_height_σ (hk : 0 ≤ K) (hA : 0 ≤ A) (hn : 0 < n)
    (hm : ∀ f, Measurable fun z => V z f)
    (hx : ∀ u v z, (Real.exp x)^6*‖windowSlot_σ V x (u,v) z‖ ≤
      OffBall.Source.row (short_time x) (Real.exp x) K (V z) u)
    (hb : ∀ u, let Y (z) := OffBall.Source.row (short_time x) (Real.exp x) K (V z) u
      Integrable (fun z => Y z^n) μ ∧ (∫ z, Y z^n ∂μ) ≤ A^n) : SlotBound_σ μ V x n A := by
  refine ⟨hA,slot_meas_σ hm x,?_⟩
  rintro ⟨u,v⟩
  have hu (z) := OffBall.Source.row_nonneg (short_time x) (Real.exp_pos x) hk (V z) u
  have hi := (eLpNorm_nonneg_nat_le_iff μ hu hA hn (hb u).1).mpr (hb u).2
  rw [← one_mul A]
  refine lp_of_scaled zero_le_one hA hu ?_ hi
  intro z
  rw [one_mul]
  exact hx u v z

variable {N B : ℝ} [IsProbabilityMeasure μ]

theorem SlotBound_σ.main (h : SlotBound_σ μ V x n (slotSize N))
    (d : SlotBound_σ μ D x n (B*(slotSize N)^2)) (hn : 0 < n) (i : Fin n) :
    Height x ((cumulantWeightSum (Fin n)*B)*tiny N^(255*(n+1)))
      (physicalHeatCumulant μ (short_time x) (vary V D i)) := by
  have he : n+1 = 2+(n-1) := by omega
  rw [he,pow_mul,pow_add,mul_assoc,← mul_assoc B]
  exact h.production d i

theorem SlotBound_σ.jump (h : SlotBound_σ μ V x n (slotSize N))
    (d : SlotBound_σ μ D x n (slotSize N)) (hn : 0 < n) (hN : 1 ≤ N)
    (hd : Changes_σ μ D V x n (N^(-6:ℝ))) :
    Height (n := n) x (replaceCost n 1 1 * tiny N^3072)
      (fun z => tensor_σ μ D x z - tensor_σ μ V x z) := by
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


end Critical.Shield.Alarm.Mass.Force
