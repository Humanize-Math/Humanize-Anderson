import PaperAlignment.PowerInput
import Critical.AnnulusPowerArc

/-! Interpolate spatial powers against the natural L² scale without losing
a volume factor. The same exceptional set works for all the inputs and powers. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 570000
local notation "ν" => (volume : Measure UnitTorus)

def MassPower (u : UnitTorusL2) (p : ℕ) (D : ℝ) : Prop :=
  Integrable (fun y => ‖u y‖^p) ν ∧ (∫ y, ‖u y‖^p ∂ν) ≤ D

theorem MassPower.between {u : UnitTorusL2} {l p k : ℕ} {D E : ℝ}
    (h : MassPower u l D) (h' : MassPower u k E) (hl : l ≤ p) (hk : p ≤ k) :
    MassPower u p (D+E) := by
  have he (y : UnitTorus) : ‖u y‖^p ≤ ‖u y‖^l + ‖u y‖^k := by
    rcases le_total ‖u y‖ 1 with hy|hy
    · exact (pow_le_pow_of_le_one (norm_nonneg _) hy hl).trans
        (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ hy hk).trans (le_add_of_nonneg_left (by positivity))
  have hi := h.1.add h'.1
  have hp : Integrable (fun y => ‖u y‖^p) ν := by
    refine hi.mono' ((Lp.aestronglyMeasurable u).norm.pow _) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖u y‖^p)]
    exact he y
  refine ⟨hp,(integral_mono hp hi he).trans ?_⟩
  simp only [Pi.add_apply,integral_add h.1 h'.1]
  exact add_le_add h.2 h'.2

theorem MassPower.mono {u : UnitTorusL2} {p : ℕ} {D E : ℝ}
    (h : MassPower u p D) (he : D ≤ E) : MassPower u p E := ⟨h.1,h.2.trans he⟩

open Trajectory.FirstContact Method.Vary.Gauge.Room

theorem contact_output {Ω : Type} [MeasurableSpace Ω] {β C D r : ℝ}
    {a : Contact (ℕ → Ω) β} {z : ℕ → Ω} (hr : a.S = r^2) (hD : 1 ≤ D)
    (h : PowerArc16 a z D C) {f : UnitTorusL2} (hf : ‖f‖ ≤ C) :
    ∀ p : ℕ, 2 ≤ p → p ≤ 16 →
      MassPower (a.G z f) p (((C/β)^2+1)*r^4*D) := by
  have h₀ : ‖a.G z f‖ ≤ a.S*C/β := by
    refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 f).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf a.positive.le) a.pos.le
  have h₂ : MassPower (a.G z f) 2 ((C/β)^2*r^4) := by
    refine ⟨(Lp.memLp _).integrable_norm_pow (p:=2) (by decide),?_⟩
    rw [← input_square]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq ?_
    rw [hr]
    ring
  intro p hl hk
  have h₁₆ : MassPower (a.G z f) 16 (D*a.S^2) := h f hf
  refine (h₂.between h₁₆ hl hk).mono ?_
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (C/β)^2*r^4)]

end Critical.Shield.Spatial

