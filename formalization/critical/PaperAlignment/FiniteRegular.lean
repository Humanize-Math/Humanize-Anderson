import PaperAlignment.FiniteExponent
import PaperAlignment.FiniteDifferential
import PaperAlignment.FiniteFourierBounds

/-! All matrix derivatives are obtained before restricting to symmetric matrices. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

theorem low_positive (T : ℝ) : ∀ᵐ z ∂loMeasure T, 0 < z.1 ∧ 0 ≤ lo m z := by
  unfold loMeasure
  have hh : ∀ᵐ z : P ∂(volume.restrict (Ioc 0 T)).prod volume, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact hh.mono fun z ht => ⟨ht.1,mul_nonneg ht.1.le (density_nonneg m z.2)⟩

theorem high_positive (hT : 1 ≤ T) : ∀ᵐ z ∂hiMeasure T, 0 < z.1 ∧ 0 ≤ hi m z := by
  unfold hiMeasure
  have hh : ∀ᵐ z : P ∂(volume.restrict (Ioi T)).prod volume, z.1 ∈ Ioi T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hh] with z ht
  have hp := (zero_lt_one.trans_le hT).trans ht
  exact ⟨hp,mul_nonneg hp.le (sub_nonneg.mpr (density_le_one m z.2))⟩

theorem low_budget (hT : 1 ≤ T) : Budget (loMeasure T) cube exponent rad (lo m) :=
  kinetic_budget ((low_positive m T).mono fun _ hz => ⟨hz.1.le,hz.2⟩) (lo_integrable m hT)

theorem high_budget (hT : 1 ≤ T) : Budget (hiMeasure T) cube exponent rad (hi m) :=
  kinetic_budget ((high_positive m hT).mono fun _ hz => ⟨hz.1.le,hz.2⟩) (hi_integrable m hT)

theorem low_order (T : ℝ) : Order (loMeasure T) rad (lo m) 0 (lo m) := by
  refine ⟨(lo_measurable m).aestronglyMeasurable,?_⟩
  filter_upwards [low_positive m T] with z hz
  rw [Real.norm_of_nonneg hz.2,pow_zero,mul_one]

theorem high_order (hT : 1 ≤ T) : Order (hiMeasure T) rad (hi m) 0 (hi m) := by
  refine ⟨(hi_measurable m).aestronglyMeasurable,?_⟩
  filter_upwards [high_positive m hT] with z hz
  rw [Real.norm_of_nonneg hz.2,pow_zero,mul_one]

theorem term_value (u : P → ℝ) (Q : Entries) (z : P) :
    term exponent u Q z = u z * Real.exp (-z.1 * matrixForm (Matrix.of Q) z.2) := by
  rw [term,exponent_apply,smul_eq_mul,mul_comm]

def regular (m : UnitTorusMollifier) (Q : Entries) :=
  laplace (loMeasure 1) exponent (lo m) Q - laplace (hiMeasure 1) exponent (hi m) Q

theorem regular_smooth : ContDiffOn ℝ ∞ (regular m) cube :=
  ((low_budget m le_rfl).smooth (low_order m 1)).sub
    ((high_budget m le_rfl).smooth (high_order m le_rfl))

end Critical.TwoLoop.Return.FinitePart
