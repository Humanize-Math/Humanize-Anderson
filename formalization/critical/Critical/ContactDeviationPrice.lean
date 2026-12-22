import Critical.ContactTailPrice

/-! Only one level of the subgaussian estimate is used in the
large-value test. In units of the coupling this level tends to
infinity and its square absorbs every fixed polynomial. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

theorem loss_tendsto : Tendsto lossFactor (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/64)).comp tendsto_inv_nhdsGT_zero

theorem deviation_price {a C : ℝ} (ha : 0 < a) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, C*Real.exp (-a*lossFactor g^2) ≤ g^58 := by
  let k := (32:ℕ)*58
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).const_mul C
  rw [mul_zero] at ht
  have h : ∀ᶠ x : ℝ in atTop, C * (x^k * Real.exp (-a*x)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp loss_tendsto).eventually h,
    self_mem_nhdsWithin] with g he hg
  change 0 < g at hg
  change C * ((lossFactor g ^ 2)^k * Real.exp (-a*lossFactor g^2)) ≤ 1 at he
  have hp : (lossFactor g^2)^k = (g^58)⁻¹ := by
    have hu : lossFactor g ^ 64 = g⁻¹ := by
      rw [lossFactor,← Real.rpow_mul_natCast (inv_nonneg.mpr hg.le)]
      norm_num
    rw [show k = 32*58 from rfl, pow_mul,← pow_mul (lossFactor g) 2 32,show (2:ℕ)*32 = 64 by rfl,hu,inv_pow]
  rw [hp,mul_left_comm C,← div_eq_inv_mul] at he
  exact (div_le_iff₀ (by positivity)).mp he |>.trans_eq (one_mul _)

variable {Ω : Type*} [MeasurableSpace Ω]

structure Deviations (Q : ProbabilityMeasure Ω)
    (F : Ω → UnitTorus × UnitTorus → ℂ) (w g U a C : ℝ) : Prop where
  cutoff : ∀ z p, ‖F z p‖ ≤ majorant w U p
  exceptional : ∀ p, (Q : Measure Ω).real {z | lossFactor g*g*majorant w U p < ‖F z p‖} ≤
    C*Real.exp (-a*lossFactor g^2)

theorem Deviations.tail {Q : ProbabilityMeasure Ω} {F : Ω → UnitTorus × UnitTorus → ℂ}
    {w g U a C : ℝ} (h : Deviations Q F w g U a C)
    (he : C*Real.exp (-a*lossFactor g^2) ≤ g^58) :
    TailRows Q F w g (lossFactor g) U :=
  ⟨h.cutoff,fun p => (h.exceptional p).trans he⟩

end Critical.Stay.Source
