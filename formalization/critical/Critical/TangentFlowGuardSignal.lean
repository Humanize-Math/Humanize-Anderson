import Critical.TangentFlowGuardMean
import Critical.TangentFlowSourceMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardSignalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open TwoLoop.Return.Difference.Fourth (even even_apply)
variable {F : Set Ω} {U V D : Channels Ω} {g H J A : ℝ}

namespace Guard

def extra (μ : Measure Ω) (U : Channels Ω) (F : Set Ω) : I → ℝ :=
  even (fun k => -(avg μ (Fᶜ.indicator (U k k).tangent)).re)

private theorem subtract {X Y : Random Ω} (hx : Integrable X μ) (hy : Integrable Y μ) :
    avg μ (X-Y) = avg μ X - avg μ Y := integral_sub hx hy

theorem signal (h : Guard μ F U V D t A H) :
    paired μ V - paired μ U = paired μ D + extra μ U F := by
  have he (k : I) : avg μ (V k k).tangent - avg μ (U k k).tangent =
      avg μ (D k k).tangent - avg μ (Fᶜ.indicator (U k k).tangent) := by
    have hc := Discard.common_ok (h.after k k) (h.before k k) h.meas
    have hl := Discard.lost_ok (h.before k k) h.meas
    rw [h.common k k,← subtract (h.after k k).finite (h.before k k).finite]
    change avg μ (gapSlot (V k k) (U k k)).tangent = _ - avg μ (Discard.lost F (U k k)).tangent
    rw [Discard.loss_eq (h.vanish _ _),← subtract hc.finite hl.finite]
    rfl
  funext k
  have h₁ := congrArg Complex.re (he k)
  have h₂ := congrArg Complex.re (he (-k))
  simp only [paired,extra,even_apply,Pi.sub_apply,Pi.add_apply,Complex.sub_re] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem lost [IsProbabilityMeasure μ] (h : Guard μ F U V D t A H)
    (hu : radiusTime t ≤ 1) (hh : 0 ≤ H) (k : I) :
    |extra μ U F k| ≤ Real.exp (-25*A)*H*(1+frequency k)^2 := by
  have he (l : I) : |-(avg μ (Fᶜ.indicator (U l l).tangent)).re| ≤
      Real.exp (-25*A)*H*(1+frequency l)^2 := by
    rw [abs_neg]
    refine (Complex.abs_re_le_norm _).trans (((h.cut l l).mean (by decide)).trans ?_)
    change _ * ((1+radiusTime t*frequency l)*(1+radiusTime t*frequency l)) ≤ _
    rw [sq]
    have hn : 0 ≤ frequency l := squareSum_nonneg _
    have ht := pos t
    gcongr <;> exact mul_le_of_le_one_left hn hu
  have hp := he (-k)
  rw [opposite_frequency] at hp
  rw [extra,even_apply,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((abs_add_le _ _).trans ?_)
  exact (add_le_add (he k) hp).trans_eq (by ring)

theorem price [IsProbabilityMeasure μ] (h : Guard μ F U V D t A H)
    (hu : radiusTime t ≤ 1) (hh : 0 ≤ H) (hg : Real.exp (-A) ≤ g^3)
    (h₁ : g ≤ 1) :
    Variation (extra μ U F) (radiusTime t) (radiusTime t) (Real.exp (-A)*g*H) := by
  have ht := pos t
  refine (Variation.of_raw (by positivity) ht hu (h.lost hu hh)).weaken ?_ ht.le
  have hc : 400000 ≤ Real.exp A^4 := le_trans
    (by norm_num : (400000:ℝ) ≤ 40^4) (pow_le_pow_left₀ (by norm_num) h.large _)
  have hn : 0 ≤ A := Real.exp_le_exp.mp (by rw [Real.exp_zero]; linarith only [h.large])
  have he : Real.exp (-A) ≤ g := by
    refine hg.trans ?_
    have hp : 0 ≤ g := by
      by_contra! h₀
      rw [pow_succ] at hg
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h₀.le)
        ((Real.exp_pos _).trans_le hg)
    simpa using pow_le_pow_of_le_one hp h₁ (show 1 ≤ (3:ℕ) by decide)
  rw [div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
    h.start (by positivity) (by positivity)).trans ?_
  rw [show Real.exp A^4 * (Real.exp (-25*A)*H)*Real.exp A^6 =
      (Real.exp A^4 * Real.exp (-25*A)*Real.exp A^6)*H by ring]
  refine mul_le_mul_of_nonneg_right
    (le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)) hh
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hn]
end Guard

end Critical.Tangent.Cubic
