import Critical.GapCount
import Critical.Gap

/-!
# From screened operators to final spectral counts

The gap at each intermediate scale applies to the final operator because
all further insertions have positive quadratic form. The correction at
that scale is the physical Fourier multiplier, whose trace constant is
uniform over the sequence of radii and the final eigenbasis.
-/

noncomputable section
namespace Critical.ScreenCount
open PAM4D FixedMass
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def traceConstant : ℝ := GapCount.exists_trace.choose

theorem traceConstant_nonneg : 0 ≤ traceConstant := GapCount.exists_trace.choose_spec.1

abbrev Operator := UnitTorusDomain →ₗ[ℂ] UnitTorusL2

/-- Only the perturbation of the free operator is supplied to the
screening argument. It can include an anisotropic principal part. -/
def perturbation (A : Operator) : Screen.Form := fun f =>
  (⟪(f : UnitTorusL2), A f⟫_ℂ).re - (⟪(f : UnitTorusL2), bareDomainOperator 1 f⟫_ℂ).re

theorem energy_eq (A : Operator) {t : ℝ} (ht : 0 < t) (f : UnitTorusDomain) :
    Screen.energy (perturbation A) ht f = (⟪(f : UnitTorusL2), A f⟫_ℂ).re +
      (⟪(f : UnitTorusL2), freeCorrection 1 t zero_lt_one ht (f : UnitTorusL2)⟫_ℂ).re := by
  change _ - (⟪(f : UnitTorusL2), bareDomainOperator 1 f⟫_ℂ).re +
    (⟪(f : UnitTorusL2), bareDomainOperator 1 f +
      freeCorrection 1 t zero_lt_one ht (f : UnitTorusL2) -
      (0 : UnitTorusOperator) (f : UnitTorusL2)⟫_ℂ).re = _
  rw [ContinuousLinearMap.zero_apply, sub_zero, inner_add_right, Complex.add_re]
  ring

/-- Input at the fully inserted endpoint. The microscopic perturbation
bound allows a relative error in the principal part. -/
structure Data (v : LowProject.Basis) (e : ℕ → ℝ) (D δ B : ℝ) where
  last : ℕ
  t : ℕ → ℝ
  A : ℕ → Operator
  chain : Screen.Chain (fun j => perturbation (A j)) t δ last
  small : δ ≤ 1
  endtime : t last ≤ 1
  final : δ / (2 * t last) ≤ D
  positive : ∀ j < last, ∀ f : UnitTorusDomain,
    (⟪(f : UnitTorusL2), A j f⟫_ℂ).re ≤ (⟪(f : UnitTorusL2), A (j+1) f⟫_ℂ).re
  relative : ∀ f : UnitTorusDomain,
    ‖A last f - torusFreeGenerator 1 f‖ ≤
      3/4 * ‖torusFreeGenerator 1 f‖ + B / t 0 * ‖(f : UnitTorusL2)‖
  mem : ∀ i, v i ∈ UnitTorusDomain
  eig : ∀ i, A last ⟨v i,mem i⟩ = (e i : ℂ) • v i

namespace Data
variable {v : LowProject.Basis} {e : ℕ → ℝ} {D δ B : ℝ} (d : Data v e D δ B)

theorem kinetic (i : ℕ) :
    ‖torusFreeGenerator 1 ⟨v i,d.mem i⟩‖ ≤ 4 * (|e i| + B / d.t 0) := by
  let f : UnitTorusDomain := ⟨v i,d.mem i⟩
  have hh : ‖torusFreeGenerator 1 f‖ ≤ ‖d.A d.last f‖ + ‖d.A d.last f - torusFreeGenerator 1 f‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (d.A d.last f) (d.A d.last f - torusFreeGenerator 1 f)
  have he : ‖d.A d.last f‖ = |e i| := by
    rw [show d.A d.last f = _ from d.eig i, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, v.orthonormal.norm_eq_one, mul_one]
  have hr := d.relative f
  rw [show ‖(f : UnitTorusL2)‖ = 1 from v.orthonormal.norm_eq_one i, mul_one] at hr
  change ‖torusFreeGenerator 1 f‖ ≤ _
  linarith only [hh,he,hr]

private theorem monotone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d.last) :
    d.t i ≤ d.t j ∧ ∀ f : UnitTorusDomain,
      (⟪(f : UnitTorusL2), d.A i f⟫_ℂ).re ≤ (⟪(f : UnitTorusL2), d.A j f⟫_ℂ).re := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ => le_rfl⟩
  | succ j _ ih =>
    obtain ⟨ht,hA⟩ := ih (Nat.le_of_succ_le hj)
    exact ⟨ht.trans (d.chain.step j hj).1,fun f => (hA f).trans (d.positive j hj f)⟩

/-- The gap persists after every later positive insertion. -/
theorem gap (hδ : 0 < δ) (j : ℕ) (hj : j ≤ d.last) (f : UnitTorusDomain) :
    δ / d.t j * ‖(f : UnitTorusL2)‖^2 ≤
      (⟪(f : UnitTorusL2), d.A d.last f⟫_ℂ).re +
      (⟪(f : UnitTorusL2), freeCorrection 1 (d.t j) zero_lt_one
        (d.chain.positive j) (f : UnitTorusL2)⟫_ℂ).re := by
  have h := d.chain.post hδ j hj f
  rw [energy_eq] at h
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (show δ ≤ 3*δ by linarith) (d.chain.positive j).le)
    (Screen.mass_nn f)).trans (h.trans ?_)
  exact add_le_add (d.monotone hj le_rfl |>.2 f) le_rfl

def toGap (hδ : 0 < δ) : GapCount.Data v e D δ B traceConstant where
  last := d.last
  t := d.t
  L j := freeCorrection 1 (d.t j) zero_lt_one (d.chain.positive j)
  positive := d.chain.positive
  step j hj := (d.chain.step j hj).2.1.trans
    (mul_le_mul_of_nonneg_right (by linarith only [d.small]) (d.chain.positive j).le)
  final := d.final
  mem := d.mem
  kinetic := d.kinetic
  gap j hj := GapCount.gap_of_form d.mem d.eig (d.gap hδ j hj)
  trace j hj := GapCount.exists_trace.choose_spec.2 (d.chain.positive j)
    ((d.monotone hj le_rfl).1.trans d.endtime) v

include d in
theorem count (hD : 1 ≤ D) (hδ : 0 < δ) (hB : 0 ≤ B)
    (u : ℝ) (hu : D ≤ u) (J : Finset ℕ) (hJ : ∀ i ∈ J, |e i| ≤ u) :
    (J.card:ℝ) ≤ GapCount.constant δ B traceConstant * u^2 :=
  (d.toGap hδ).count hD hδ hB traceConstant_nonneg u hu J hJ

end Data
end Critical.ScreenCount
