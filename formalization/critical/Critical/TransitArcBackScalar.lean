import Critical.TransitArcSourceLow

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

def ZeroTest (μ : Measure Ω) (t : ℝ) (V : Channels Ω) (A : ℝ) :=
  ∀ l, radiusTime t * (damping (radiusTime t) l * ‖d2 μ (V 0 l) (V l 0)‖) ≤
    A/(512*(1+Stay.traceMass)) * weight (radiusTime t) l

theorem Series.base {A : ℝ} (h : Series μ a t V) (ha : 0 ≤ A) (hf : ZeroTest μ t V A) :
    radiusTime t * ‖raw μ a t V 0 - 2*P μ a t V 0*B μ V 0‖ ≤ A/4 := by
  have ht := pos t
  have hp := Stay.traceMass_nonneg
  let D := A/(512*(1+Stay.traceMass))
  have hd : 0 ≤ D := by unfold D; positivity
  have hc := trace_bound (div_nonneg hd ht.le) (h.connected 0) (fun l => by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ (radiusTime t)]
    exact hf l)
  have he : 128*Stay.traceMass*D ≤ A/4 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 128*Stay.traceMass ≤ 128*(1+Stay.traceMass) by linarith) hd) ?_
    unfold D
    apply le_of_eq
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left hc ht.le).trans (le_trans (le_of_eq
    (by field_simp)) he)

theorem Series.scalar {A : ℝ} (h : Series μ a t V) (ha : 0 ≤ A) (hf : ZeroTest μ t V A)
    (hz : radiusTime t * ‖Z μ V 0‖ ≤ 1/16) :
    radiusTime t * ‖raw μ a t V 0‖ ≤ A/4 + radiusTime t*‖B μ V 0‖/4 := by
  have ht := (pos t).le
  have hp : ‖P μ a t V 0‖ ≤ 1/8 := by
    rw [P,norm_mul]
    refine (mul_le_mul_of_nonneg_right (coeff_bound a t 0) (norm_nonneg _)).trans ?_
    linarith only [hz]
  let z := 2*P μ a t V 0*B μ V 0
  have he := norm_add_le (raw μ a t V 0 - z) z
  rw [sub_add_cancel] at he
  refine (mul_le_mul_of_nonneg_left he ht).trans ?_
  rw [mul_add]
  refine add_le_add (h.base ha hf) ?_
  unfold z
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (norm_nonneg (B μ V 0))) ht]

end Critical.Tangent.Cubic.Feed
