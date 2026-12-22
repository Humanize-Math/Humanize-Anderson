import Critical.LoopKineticDiagonal

/-! The exact logarithmic term is independent of the angular
distribution of the mollifier at all frequencies. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)

theorem debit_sum (ht : 0 < τ) (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R)
    (hz : HasSum (lattice m ε τ 1) C) :
    HasSum (debit m ε τ H) (variance m ε τ 1 H + H.trace/2 * C) := by
  have hh := (second_sum m ht identity_cube hr hH hz.summable).1
  have ha := angular_trace m hz.summable H
  have hd := (angular_diag m hz.summable 0).summable.hasSum
  have hb := (hh.add (ha.mul_left 2)).add ((hz.sub hd).mul_left (H.trace/2))
  rw [show variance m ε τ 1 H + 2*(H.trace/4 * (∑' k, radialTrace m ε τ k)) +
    H.trace/2 * (C - ∑' k, radialTrace m ε τ k) =
    variance m ε τ 1 H + H.trace/2 * C by ring] at hb
  exact hb

theorem debit_uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
      Summable (debitWeight m L⁻¹ τ) ∧ (∑' k, debitWeight m L⁻¹ τ k) ≤ B := by
  obtain ⟨B,hB,h⟩ := endpoint_bound
  obtain ⟨D,hD,h'⟩ := first_control m
  have hi := infrared_summable.hasSum
  have h₀ := tsum_nonneg infrared_nonneg
  refine ⟨4*B+480*m.radius^2*D+2*(∑' k, infrared k),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*m.radius)] with L hl hx
  intro τ ht hu
  have hp : 0 < L := by linarith
  obtain ⟨ha,hb⟩ := h τ ht hu
  obtain ⟨hc,hd⟩ := h' hl hx ht hu identity_cube
  have hh := ((ha.hasSum.mul_left 4).add (hc.hasSum.mul_left (480*m.radius^2*L⁻¹^2))).add
    (hi.mul_left 2)
  refine ⟨hh.summable,hh.tsum_eq.le.trans ?_⟩
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) ?_) le_rfl
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 480*m.radius^2*L⁻¹^2)).trans_eq
    (by field_simp;ring)

theorem angle_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {ℓ R : ℝ} {H : KineticMatrix},
      1 ≤ ℓ → 2*ℓ^2 ≤ L^2 → 0 ≤ R → (∀ i j, |H i j| ≤ R) →
      |variance m L⁻¹ ((L⁻¹*ℓ)^2) 1 H + H.trace/2 * isotropic m L ℓ| ≤ R*C := by
  obtain ⟨B,hB,h⟩ := debit_uniform m
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (8*m.radius)] with L hc hl hx
  intro ℓ R H ht hu hr hH
  have hw := zero_lt_one.trans_le ht
  have h₁ : 0 < (L⁻¹*ℓ)^2 := by positivity
  have h₂ : (L⁻¹*ℓ)^2 ≤ 1 := by
    rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    linarith only [hu,sq_nonneg ℓ]
  obtain ⟨hi,hb⟩ := hc h₁ h₂
  have hz := debit_sum m h₁ hr hH (unit_series m hl hx hw hu)
  obtain ⟨he,hv⟩ := estimate (hi.hasSum.mul_left R) (debit_bound m h₁ hr hH _)
  rw [← he.unique hz]
  exact hv.trans (mul_le_mul_of_nonneg_left hb hr)

end Critical.TwoLoop.Return.Kinetic
