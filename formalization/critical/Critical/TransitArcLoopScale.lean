import Critical.TransitArcSourceRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


variable {N σ r y : ℝ}

def limitAt (N σ r t : ℝ) (l : I) :=
  pairSize N σ r t * weight (radiusTime t) l / damping (radiusTime t) l

theorem limitAt_pos (hn : 0 < N) (hs : 0 < σ) (r t : ℝ) (l : I) :
    0 < limitAt N σ r t l := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  exact div_pos (mul_pos (by unfold pairSize;positivity) (weight_pos (pos _) _))
    (damping_pos _ _)

theorem limitAt_scaled (N σ r t : ℝ) (l : I) :
    limitAt N σ r t l / Real.exp t =
      σ/Origin.root N^8 * (Real.exp t/N + Real.exp r) *
        (weight (radiusTime t) l/radiusTime t) / damping (radiusTime t) l := by
  unfold limitAt pairSize
  rw [Real.exp_sub,radiusTime]
  have he := (Real.exp_pos t).ne'
  simp only [div_eq_mul_inv,inv_pow]
  field_simp
  ring

theorem limitAt_mono (hn : 0 < N) (hs : 0 < σ) (r : ℝ) (l : I) (ht : t ≤ y) :
    limitAt N σ r t l / Real.exp t ≤ limitAt N σ r y l / Real.exp y := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  have h₀ := pos t
  have h₁ := pos y
  have h₂ : radiusTime t ≤ radiusTime y :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) _
  have hw : weight (radiusTime t) l/radiusTime t ≤ weight (radiusTime y) l/radiusTime y := by
    rw [div_le_iff₀ h₀]
    exact (weight_mono h₀ h₂ l).trans_eq (by ring)
  have hd : damping (radiusTime y) l ≤ damping (radiusTime t) l := by
    rw [damping,damping,Real.exp_le_exp,matrixSymbol_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₂]) (massiveFrequency_pos zero_lt_one l).le
  rw [limitAt_scaled,limitAt_scaled]
  refine le_trans (div_le_div_of_nonneg_right ?_ (damping_pos _ _).le)
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity)
      (div_nonneg (weight_pos h₁ l).le h₁.le)) (damping_pos _ _) hd)
  refine mul_le_mul ?_ hw (div_nonneg (weight_pos h₀ l).le h₀.le) (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr ht) hn.le) le_rfl) (by positivity)

end Critical.Tangent.Cubic.Feed
