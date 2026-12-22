import Critical.ContactArcPrice
import Critical.ContactArcQuadratic

/-! Initial height of the actual zero-mode path for the full range
of admissible matrices. The constant depends only on the mollifier,
the outer mass window and the gap. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem initial_potential (z : ℕ → Ω) :
    (m.reached W φ q p r h 0).start.V z =
      -initialEffectivePotential B p.i.strength p.i.ε (p.c-1)
        (φ.sample (Seed.copy W 0) p.i.ε z) := by
  change -initialEffectivePotential B p.i.strength p.i.ε (p.c-1)
    (Resampling.field φ (Seed.copy W 0) p.i (restore W z)) = _
  rw [restore_field]

include ht hp hd in
theorem initial_height {D J : ℝ} (hD : ∀ x, ‖initialNoiseTest φ p.i.positive x‖ ≤ D/p.i.ε^2)
    (hm : |p.c-1| ≤ J*p.g^2/p.i.ε^2) :
    |m.track W φ q p r h 0 (r.logPoint 0)| ≤ (J+(D^2+J)/β)*p.g^2 := by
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
  have hh := y.first_error (Seed.product P) hu hi
  rw [hl,hs,hv] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left hq
    (mul_nonneg ht'.le (div_nonneg ht'.le q.setup.beta.le)))
  have h₂ := (abs_add_le (arcMean y.a y.b (Seed.product P) (r.logPoint 0) - τ * -(p.c-1))
    (τ * -(p.c-1))).trans (add_le_add_right h₁ _)
  rw [sub_add_cancel,abs_mul,abs_of_pos ht',abs_neg,add_comm _ (τ * |p.c-1|)] at h₂
  exact h₂.trans (seed_charge h.hl h.hb q.setup.beta (point_mass p.size.length p.mass) hm)

end Critical.Shield.Method
