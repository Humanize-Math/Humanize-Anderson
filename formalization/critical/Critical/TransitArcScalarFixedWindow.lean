import Critical.TransitArcScalarLinks
import Critical.TransitArcScalarCoeff

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcScalarLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}

open Tangent.Origin
variable {N : ℝ}

def FixedWindow (N : ℝ) : Prop :=
  ∀ (a L : Coordinates.Kinetic) {s : ℝ}, 0 < s → Real.sqrt s ≤ 1/N →
    ‖a‖ ≤ radius → ‖a‖ ≤ Tangent.Origin.root N/N → ‖L‖ ≤ 1 →
    |(∑' k, wire none s k)-leading a| ≤ 1/Tangent.Origin.root N^95 ∧
    |(∑' k, fixedTerm L s k)-leadingMark a L| ≤ 1/Tangent.Origin.root N^95

theorem fixed_windows : ∀ᶠ N in atTop, FixedWindow N := by
  obtain ⟨A,hA⟩ := nearby
  filter_upwards [eventually_ge_atTop (12:ℝ),
    grows.eventually (eventually_ge_atTop (2:ℝ)),
    grows.eventually (eventually_ge_atTop A),
    grows.eventually (eventually_ge_atTop (wireCost none)),
    grows.eventually (eventually_ge_atTop (992*spreadCost))]
    with N hn ht h₀ h₁ h₂ a L s hs hq ha ha' hL
  have hp : 0 < N := by linarith only [hn]
  have hr : 1 ≤ Tangent.Origin.root N := by linarith only [ht]
  have hu := zero_lt_one.trans_le hr
  have he : s ≤ 1/12 := by
    have hh := hq.trans (one_div_le_one_div_of_le (by norm_num) hn)
    rw [← Real.sq_sqrt hs.le]
    exact (pow_le_of_le_one (Real.sqrt_nonneg _) (hh.trans (by norm_num))
      (by decide : (2:ℕ) ≠ 0)).trans hh
  have hb : Tangent.Origin.root N*(1/N) + Tangent.Origin.root N*(Tangent.Origin.root N/N) ≤ 1/Tangent.Origin.root N^95 := by
    have h₃ : Tangent.Origin.root N + Tangent.Origin.root N^2 ≤ Tangent.Origin.root N^5 := by
      have hh := le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0)
      have hh' := mul_le_mul_of_nonneg_right ht (sq_nonneg (Tangent.Origin.root N))
      exact le_trans (by linarith only [hh,hh'] : Tangent.Origin.root N + Tangent.Origin.root N^2 ≤ Tangent.Origin.root N^3)
        (pow_le_pow_right₀ hr (by decide))
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h₃ hp.le).trans_eq ?_)
    · ring
    rw [div_eq_div_iff hp.ne' (by positivity),← pow_add,one_mul]
    exact hundred hp
  have h₄ := mul_le_mul h₀ ha' (norm_nonneg _) hu.le
  constructor
  · have hh := wire_rate none hs (he.trans (by norm_num))
    exact (abs_sub_le _ (8*target none) _).trans ((add_le_add
      (hh.trans (mul_le_mul h₁ hq (Real.sqrt_nonneg _) hu.le))
      ((hA.value a ha).trans h₄)).trans hb)
  have hh := (fixedTerm_rate L hs he).2
  have hc := spreadCost_pos
  exact (abs_sub_le _ (8*target (some L)) _).trans ((add_le_add
    (hh.trans ((mul_le_of_le_one_right (by positivity) hL).trans
      (mul_le_mul h₂ hq (Real.sqrt_nonneg _) hu.le)))
    ((hA.derivative a ha L).trans ((mul_le_of_le_one_right
      (mul_nonneg hA.positive (norm_nonneg _)) hL).trans h₄))).trans hb)

end Critical.LinearFlow.Meter.Trace
