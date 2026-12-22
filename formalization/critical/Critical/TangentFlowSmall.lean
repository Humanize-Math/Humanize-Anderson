import Critical.TangentFlowExponent


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {D L r : ℝ}

def allowanceScale (N : ℝ) := N^(1/400000:ℝ)

structure LargeScale (N : ℝ) : Prop where
  low : 10000000000 ≤ allowanceScale N
  trace : Stay.traceMass ≤ allowanceScale N

theorem largeScale : ∀ᶠ N in atTop, LargeScale N := by
  have h : Tendsto allowanceScale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400000)
  filter_upwards [h.eventually (eventually_ge_atTop 10000000000),
    h.eventually (eventually_ge_atTop Stay.traceMass)] with N hn ht
  exact ⟨hn,ht⟩

namespace LargeScale
variable {N : ℝ} (h : LargeScale N)
include h

theorem one : 1 ≤ allowanceScale N := by linarith only [h.low]

theorem prices (hd : 0 ≤ D) (_hl : 0 ≤ L)
    (hd' : D ≤ allowanceScale N) (hl' : L ≤ allowanceScale N) :
    L * pairCost (2048*D) ≤ allowanceScale N ^ 4 := by
  let r := allowanceScale N
  have h₀ : 0 < r := zero_lt_one.trans_le h.one
  have h₁ : r ≤ r^2 := le_self_pow₀ h.one (by decide)
  have ht := Stay.traceMass_nonneg
  have hb : pairCost (2048*D) ≤ r^3 := by
    unfold pairCost
    have hh := mul_le_mul h.trace hd' hd h₀.le
    have hm : 10000000000*r^2 ≤ r^3 :=
      (mul_le_mul_of_nonneg_right h.low (sq_nonneg r)).trans_eq (by unfold r;ring)
    unfold r at h₁ hm ⊢
    linarith only [hm,hh,hd',h₁,sq_nonneg (allowanceScale N)]
  exact (mul_le_mul hl' hb (by unfold pairCost; positivity) h₀.le).trans_eq (by unfold r;ring)

omit h in
theorem power (hn : 0 < N) : allowanceScale N ^ 10 = tinyCost N := by
  rw [tinyCost,allowanceScale,← Real.rpow_mul_natCast hn.le]
  norm_num

end LargeScale

end Critical.Tangent.Cubic
