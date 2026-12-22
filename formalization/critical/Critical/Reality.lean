import Critical.CommonKernel
import Critical.RealPart
import FixedMass.PhysicalInverseLocalReference
import FixedMass.MarkedKernelForm
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
Reality and symmetry of the limiting distribution kernel. We use matrix
entries indexed by (k,l), corresponding to kernel frequencies (k,−l).
The two identities below are preserved by every Sobolev weight.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ComplexConjugate InnerProductSpace ENNReal
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- In the exponential Fourier basis a real symmetric kernel has conjugate
coefficients under simultaneous sign reversal and under matrix transpose. -/
def RealSymmetric (x : Fourier) : Prop :=
  ∀ k l : Grid 4, x (-k,-l) = conj (x (k,l)) ∧ x (l,k) = conj (x (k,l))

theorem RealSymmetric.fixed {x : Fourier} (hx : RealSymmetric x) : realPart x = x :=
  realPart_fixed fun k => (hx k.1 k.2).1

private theorem factor_neg_pair (s : ℝ) (k l : Grid 4) :
    factor s (-k,-l) = factor s (k,l) := by
  simp only [factor, energy, frequency, gridPoint, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]

private theorem factor_swap_pair (s : ℝ) (k l : Grid 4) :
    factor s (l,k) = factor s (k,l) := by
  unfold factor energy
  rw [add_right_comm]

theorem RealSymmetric.raw_eq {x : Fourier} (hx : RealSymmetric x) (k l : Grid 4) :
    raw x (-k,-l) = conj (raw x (k,l)) ∧ raw x (l,k) = conj (raw x (k,l)) := by
  simp only [raw, (hx k l).1, (hx k l).2, factor_neg_pair, factor_swap_pair 16 k l,
    map_div₀, Complex.conj_ofReal, and_self]

theorem RealSymmetric.kernel_swap {x : Fourier} (hx : RealSymmetric x) (k l : Grid 4) :
    raw x (k,-l) = raw x (l,-k) := by
  have he := (hx.raw_eq (-k) l).1
  rw [neg_neg] at he
  exact he.trans (hx.raw_eq (-k) l).2.symm

theorem isClosed_realSymmetric : IsClosed {x | RealSymmetric x} := by
  have hc (k : Mode) : Continuous (fun x : Fourier => x k) := by
    have h : LipschitzWith 1 (fun x : Fourier => x k) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x-y) k
    exact h.continuous
  rw [show {x | RealSymmetric x} =
      ⋂ k : Grid 4, ⋂ l : Grid 4, {x : Fourier | x (-k,-l) = conj (x (k,l))} ∩
        {x : Fourier | x (l,k) = conj (x (k,l))} by ext x; simp [RealSymmetric]]
  exact isClosed_iInter fun k => isClosed_iInter fun l =>
    (isClosed_eq (hc _) (Complex.continuous_conj.comp (hc _))).inter
      (isClosed_eq (hc _) (Complex.continuous_conj.comp (hc _)))

private theorem inverse_conjugates {strength ε c : ℝ} {r : C(UnitTorus, ℂ)}
    {R : UnitTorusOperator} (h : IsDomainInverse (fixedMassOperator 1 strength ε c r) R)
    (hr : ∀ x, conj (r x) = r x) (f : UnitTorusL2) :
    R (unitTorusL2Conjugation f) = unitTorusL2Conjugation (R f) := by
  have hm (u : UnitTorusDomain) :
      fixedMassOperator 1 strength ε c r (unitTorusDomainConjugation u) =
        unitTorusL2Conjugation (fixedMassOperator 1 strength ε c r u) := by
    change bareDomainOperator 1 (unitTorusDomainConjugation u) +
      (c:ℂ) • unitTorusL2Conjugation (u : UnitTorusL2) -
        (coupling strength ε : ℂ) • torusMultiplication r (unitTorusL2Conjugation u) =
      unitTorusL2Conjugation (bareDomainOperator 1 u + (c:ℂ) • (u : UnitTorusL2) -
        (coupling strength ε : ℂ) • torusMultiplication r u)
    rw [bareDomainOperator_conjugation_commutes 1 zero_lt_one, map_sub, map_add,
      unitTorusL2Conjugation_smul, unitTorusL2Conjugation_smul, Complex.conj_ofReal,
      Complex.conj_ofReal, unitTorusL2Conjugation_torusMultiplication r hr]
  have he := h.inverse_apply (unitTorusDomainConjugation ⟨R f,h.inDomain f⟩)
  rw [hm, h.apply_inverse] at he
  exact he

/-- The Fourier identities use the actual two-sided inverse on its domain. -/
theorem realSymmetric_of_inverse {strength ε c t : ℝ} {r : C(UnitTorus, ℂ)}
    {R : UnitTorusOperator} (h : IsDomainInverse (fixedMassOperator 1 strength ε c r) R)
    (hr : ∀ x, conj (r x) = r x) {x : Fourier}
    (hx : ∀ k : Mode, x k = (factor t k : ℂ) * torusOperatorKernelCoeff R k.1 k.2) :
    RealSymmetric x := by
  intro k l
  have hs := domainInverse_inner_symmetric h
    (fixedMassOperator_inner_symmetric 1 strength ε c r hr)
    (torusOperatorMode 1 l) (torusOperatorMode 1 k)
  simp only [hx, torusOperatorKernelCoeff, factor_neg_pair, factor_swap_pair t k l,
    map_mul, Complex.conj_ofReal]
  constructor
  · rw [← unitTorusL2Conjugation_mode k, ← unitTorusL2Conjugation_mode l,
      inverse_conjugates h hr, unitTorusL2Conjugation_inner]
  · rw [inner_conj_symm, hs]

theorem realSymmetric_of_tendsto {J : Type*} {l : Filter J} [l.NeBot]
    {μ : J → Law} {ν : Law} (h : Tendsto μ l (𝓝 ν))
    (hs : ∀ j, ∀ᵐ x ∂(μ j : Measure Fourier), RealSymmetric x) :
    ∀ᵐ x ∂(ν : Measure Fourier), RealSymmetric x := by
  have he (j : J) : (μ j : Measure Fourier) {x | RealSymmetric x}ᶜ = 0 := ae_iff.mp (hs j)
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    isClosed_realSymmetric.isOpen_compl
  simp only [he, liminf_const] at hm
  exact ae_iff.mpr (le_bot_iff.mp hm)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {t u : ℝ} {ν : ℝ → Law}

private theorem sample_real (i : Cutoff) (ω : Ω) : ∀ x, conj (φ.sample W i.ε ω x) =
    φ.sample W i.ε ω x := by
  intro x
  apply Complex.ext
  · simp
  · simp [φ.sample_real W i.ε]

theorem physical_real_symmetric (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff) (c : ℝ) :
    ∀ᵐ x ∂(physicalLaw φ W i c : Measure Fourier), RealSymmetric x := by
  rw [physicalLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (kernel_measurable φ W i c).aemeasurable
    isClosed_realSymmetric.measurableSet).mpr
  filter_upwards [inverse_valid φ W i c] with ω hω
  exact realSymmetric_of_inverse hω (sample_real i ω) (kernel16_apply _)

theorem physical_realPart (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (i : Cutoff) (c : ℝ) :
    ∀ᵐ x ∂(physicalLaw φ W i c : Measure Fourier), realPart x = x :=
  (physical_real_symmetric φ W i c).mono fun _ h => h.fixed

theorem WindowLimit.real_symmetric (h : WindowLimit φ W u ν) (m : ℝ) :
    ∀ᵐ x ∂(ν m : Measure Fourier), RealSymmetric x :=
  realSymmetric_of_tendsto (h.weak m) fun z => physical_real_symmetric φ W z.1 z.2

theorem Realization.real_symmetric (r : Realization φ W t) (z : Cutoff × ℝ) :
    ∀ᵐ x ∂(r.law z : Measure Fourier), RealSymmetric x := by
  rw [law, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (r.measurable z).aemeasurable isClosed_realSymmetric.measurableSet).mpr
  filter_upwards [inverse_valid φ W z.1 z.2, r.coeff z] with ω hω hx
  exact realSymmetric_of_inverse hω (sample_real z.1 ω) hx

theorem Realization.limit_real_symmetric {m : ℝ} {μ : Law} (r : Realization φ W t)
    (h : Tendsto r.law (window φ W u (𝓝 m)) (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure Fourier), RealSymmetric x :=
  realSymmetric_of_tendsto h r.real_symmetric

end Critical
