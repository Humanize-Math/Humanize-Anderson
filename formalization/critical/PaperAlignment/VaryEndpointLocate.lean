import PaperAlignment.VaryEndpointExterior

/-! A detected mass gives a genuine bound on the center. The bound is
at the large exterior radius, not at the parabolic window width. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory.FirstContact
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

theorem center_trapped {Q : ℝ → ℝ} {a r : ℝ}
    (h : Profile Q) (hc : ∀ c, r ≤ |c-a| → Q c ≤ height Q / 2) :
    |center Q - a| ≤ r := by
  have hw (c : ℝ) : weight Q c ≠ 0 → |c-a| ≤ r := by
    intro hn
    by_contra! hgt
    exact hn (max_eq_right (sub_nonpos.mpr (hc c hgt.le)))
  have hp (c : ℝ) : 0 ≤ weight Q c := le_max_right _ _
  have hl : (a-r) * (∫ c, weight Q c) ≤ ∫ c, c * weight Q c := by
    rw [← integral_const_mul]
    refine integral_mono (h.integrable_weight.const_mul _) h.integrable_moment ?_
    intro c
    by_cases hz : weight Q c = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (hw c hz)).1]) (hp c)
  have hu : (∫ c, c * weight Q c) ≤ (a+r) * (∫ c, weight Q c) := by
    rw [← integral_const_mul]
    refine integral_mono h.integrable_moment (h.integrable_weight.const_mul _) ?_
    intro c
    by_cases hz : weight Q c = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (hw c hz)).2]) (hp c)
  have hl' : a-r ≤ center Q := (le_div_iff₀ h.mass_pos).mpr hl
  have hu' : center Q ≤ a+r := (div_le_iff₀ h.mass_pos).mpr hu
  exact abs_le.mpr ⟨by linarith only [hl'],by linarith only [hu']⟩

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def outerRadius (p : Frame) : ℝ := (Outer.threshold φ + 1)*p.g^2 / p.i.ε^2

theorem localize {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ p : Frame, N ≤ p.i.length →
      ∀ z, δ ≤ score (p.law φ W z) →
        |z-1| < p.outerRadius φ ∧ |p.referenceMass φ W - 1| ≤ p.outerRadius φ := by
  filter_upwards [uniform_exterior φ W (half_pos hd)] with N hN p hp z hz
  have h := p.profile φ W
  have hm : δ ≤ height (score ∘ p.law φ W) := hz.trans (h.le_height _)
  have hbound : ∀ c, p.outerRadius φ ≤ |c-1| → score (p.law φ W c) < δ/2 :=
    fun c hc => hN p hp c hc
  refine ⟨lt_of_not_ge (fun hh => (not_lt.mpr hz) ((hbound z hh).trans (half_lt_self hd))),
    center_trapped h ?_⟩
  intro c hc
  exact (hbound c hc).le.trans (by gcongr)

end Frame
end Critical.VaryEndpoint
