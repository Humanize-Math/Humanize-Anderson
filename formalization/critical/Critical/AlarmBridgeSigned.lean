import Critical.AlarmHalfInitial

/-! Signed initial estimate for the actual clipped potential. At
the two boundaries of a mass strip only the outward inequality is
needed. The quadratic remainder is controlled before using the gap. -/
noncomputable section
namespace Critical.Seed
open Filter PAM4D FixedMass

variable {L B A X C g D σ : ℝ} {i : Cutoff}

theorem signed_initial_mass (hl : 0 ≤ L) (hb : 0 < B) (hc : |C| ≤ L/i.ε^2)
    (hu : |σ| = 1) (hs : σ * (-C) = |C|) (hA : 0 ≤ A) (hx : σ*X ≤ A*g^2)
    (he : let τ := micro L B i
      |X - τ * -C| ≤ τ * (τ / (1/2)) * (g^2*(D/i.ε^2)^2+C^2)) :
    |C| ≤ massLimit L B A D*g^2/i.ε^2 := by
  let τ := micro L B i
  have hp : 0 < τ := micro_pos hl hb i
  have hx' : |max (σ*X) 0| ≤ A*g^2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le hx (mul_nonneg hA (sq_nonneg _))
  have hz : |max (σ*X) 0 - τ * -(-|C|)| ≤ |X - τ * -C| := by
    rw [neg_neg,← one_mul |X-τ * -C|,← hu,← abs_mul,mul_sub,mul_left_comm σ τ,hs]
    rcases le_total 0 (σ*X) with h|h
    · rw [max_eq_left h]
    have hn := mul_nonneg hp.le (abs_nonneg C)
    rw [max_eq_right h,abs_of_nonpos (show 0-τ*|C| ≤ 0 by linarith),
      abs_of_nonpos (show σ*X-τ*|C| ≤ 0 by linarith)]
    linarith only [h]
  have hh : abs (- |C|) ≤ L/i.ε^2 := by rw [abs_neg,abs_abs]; exact hc
  have he' := initial_mass (D := D) hl hb hh hx' (by
    simp only [neg_sq,sq_abs]
    exact hz.trans he)
  rwa [abs_neg,abs_abs] at he'

end Critical.Seed

namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeSignedFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

include ht hp hd in
theorem signed_recover_mass {A D σ : ℝ} (hD : ∀ x, ‖initialNoiseTest φ p.i.positive x‖ ≤ D/p.i.ε^2)
    (hu' : |σ| = 1) (hs' : σ * (-(p.c-1)) = |p.c-1|) (hA : 0 ≤ A)
    (hx : σ * m.track W φ q p r h 0 (r.logPoint 0) ≤ A*p.g^2) :
    |p.c-1| ≤ massLimit (L+1) B A D*p.g^2/p.i.ε^2 := by
  let τ := micro (L+1) B p.i
  let y := m.physicalContact W φ q p r h (r.onArc (Nat.zero_le _) (r.arc_left 0)) ht hp hd
  let V := Seed.copy W 0
  let U z := initialEffectivePotential B p.i.strength p.i.ε (p.c-1) (φ.sample V p.i.ε z)
  have he (z) : y.b.V z = -U z := m.initial_potential W φ q p r h z
  have hv : -y.s = r.logPoint 0 := neg_neg _
  have hs : y.S = τ := by
    change RealAxis.HeatSymbol.time (-r.logPoint 0) = τ
    rw [r.logPoint_time,min_eq_left (Nat.zero_le _)]
    exact r.start
  have hu (z) : ‖y.b.V z‖ ≤ B/p.i.ε^2+|p.c-1| := by
    rw [he,norm_neg]
    exact initialEffectivePotential_norm_le h.hb.le _ _ _
  have hi : Integrable (arcEntry y.a y.b (-y.s)) (Seed.product P : Measure (ℕ → Ω)) := by
    rw [hv]
    exact m.track_integrable W φ q p r h ht hp hd (Nat.zero_le _) (r.arc_left 0)
  have hl : (∫ z, y.freeEntry z ∂(Seed.product P : Measure (ℕ → Ω))) = -(p.c-1) := by
    simp only [Contact.freeEntry,he,ContinuousLinearMap.neg_apply,neg_neg]
    exact integral_initialLinearDiag φ V h.hb.le _ p.i.positive _
  have hq : (∫ z, ‖y.b.V z unitVector‖^2 ∂(Seed.product P : Measure (ℕ → Ω))) ≤
      p.g^2*(D/p.i.ε^2)^2+(p.c-1)^2 := by
    simp only [he,ContinuousLinearMap.neg_apply,norm_neg]
    exact integral_initialPotential_norm_sq_bound φ V h.hb.le _ p.i.positive _ _ hD
  have ht' : 0 < τ := micro_pos h.hl h.hb _
  have hb (z) : y.S*‖y.b.V z‖ ≤ 1/8 := by
    rw [hs]
    refine (mul_le_mul_of_nonneg_left (hu z) ht'.le).trans ?_
    rw [add_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add (point_mass p.size.length p.mass) le_rfl) ht'.le).trans
      (micro_bound h.hl h.hb p.i)
  have hh : |arcMean y.a y.b (Seed.product P) (-y.s) - y.S *
      ∫ z, y.freeEntry z ∂(Seed.product P : Measure (ℕ → Ω))| ≤
      y.S*(y.S/(1/2)) * ∫ z, ‖y.b.V z unitVector‖^2 ∂(Seed.product P : Measure (ℕ → Ω)) :=
    (y.sharpen hb).first_error (Seed.product P) hu hi
  rw [hl,hs,hv] at hh
  exact signed_initial_mass h.hl h.hb (point_mass p.size.length p.mass) hu' hs' hA hx
    (hh.trans (mul_le_mul_of_nonneg_left hq (by positivity)))

end Critical.Shield.Method



