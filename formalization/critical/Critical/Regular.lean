import Critical.EigenSeries
import Critical.Counting
import Critical.Result
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Deriving the smoothing estimate from a bounded extension of
(I + T⁴)(1 - Δ)⁻²², with T acting on the common physical domain. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal ComplexConjugate
namespace Critical.Elliptic
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

def T (i : Cutoff) (r : FieldSample) := fixedMassOperator 1 i.strength i.ε (-1) r

def Graph (i : Cutoff) (r : FieldSample) : Prop :=
  ∃ A : UnitTorusOperator, ∀ k, ∃ f g h p : UnitTorusDomain,
    (f : UnitTorusL2) = (decay k : ℂ) • torusOperatorMode 1 k ∧
    T i r f = (g : UnitTorusL2) ∧ T i r g = (h : UnitTorusL2) ∧ T i r h = (p : UnitTorusL2) ∧
    A (torusOperatorMode 1 k) = (f : UnitTorusL2) + T i r p

private theorem fourth (x : ℝ) : (1+|x|)^4 ≤ 16*(1+x^4) := by
  rcases le_total |x| 1 with h | h
  · have hh := pow_le_pow_left₀ (by positivity) (add_le_add_right h 1) 4
    nlinarith [show 0 ≤ x^4 by positivity]
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |x|)
      (show 1+|x| ≤ 2*|x| by linarith) 4
    rw [mul_pow,Even.pow_abs (show Even (4:ℕ) from ⟨2,rfl⟩)] at hh
    linarith

variable {i : Cutoff} {r : FieldSample}
theorem Basis.regular (b : Basis i r) (hr : ∀ x, conj (r x) = r x) (hg : Graph i r) :
    b.Regular := by
  obtain ⟨A,hA⟩ := hg
  refine ⟨16*(‖A.adjoint‖+1),by positivity,fun j => ?_⟩
  let d := 1 + b.t j ^ 4
  have hd : 0 < d := by unfold d; positivity
  let v := ((d⁻¹:ℝ):ℂ) • A.adjoint (b.u j)
  refine ⟨v,fun k => ?_,?_⟩
  · obtain ⟨f,g,h,p,hf,hg,hh,hp,he⟩ := hA k
    have move (y : UnitTorusDomain) :
        ⟪T i r y,b.u j⟫_ℂ = (b.t j : ℂ) * ⟪(y:UnitTorusL2),b.u j⟫_ℂ := by
      have hm := fixedMassOperator_inner_symmetric 1 i.strength i.ε (-1) r hr
        y ⟨b.u j,b.mem j⟩
      rw [b.eig j, inner_smul_right] at hm
      exact hm
    have hev : ⟪torusOperatorMode 1 k,v⟫_ℂ =
        (decay k : ℂ) * ⟪torusOperatorMode 1 k,b.u j⟫_ℂ := by
      unfold v
      rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        he, inner_add_left,move,← hp,move,← hh,move,← hg,move,hf,inner_smul_left]
      simp only [Complex.conj_ofReal, Complex.ofReal_inv]
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne')
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'), one_mul]
      unfold d
      push_cast
      ring
    rw [hev,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by
      unfold decay; have := freq_nonneg k; positivity)]
  · unfold v
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
      div_le_div_iff₀ hd (by positivity)]
    have hb := A.adjoint.le_opNorm (b.u j)
    rw [b.u.orthonormal.norm_eq_one, mul_one] at hb
    refine (mul_le_mul hb (fourth (b.t j)) (by positivity) (norm_nonneg _)).trans ?_
    unfold d
    nlinarith only [show 0 ≤ (b.t j)^4 by positivity]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem residual_real (i : Cutoff) :
    ∀ᵐ r ∂(restLaw φ W i : Measure FieldSample), ∀ x, conj (r x) = r x := by
  have hm : MeasurableSet {r : FieldSample | ∀ x, conj (r x) = r x} := by
    refine IsClosed.measurableSet ?_
    rw [show {r : FieldSample | ∀ x, conj (r x) = r x} =
      ⋂ x : UnitTorus, {r : FieldSample | conj (r x) = r x} by ext r; simp]
    exact isClosed_iInter fun x => isClosed_eq
      (Complex.continuous_conj.comp (continuous_eval_const x)) (continuous_eval_const x)
  rw [restLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (residual_measurable φ W i).aemeasurable hm).2
  filter_upwards with ω x
  apply Complex.ext
  · simp [residual]
  · simp [residual, φ.sample_real W i.ε]

/-- The two fixed-cutoff elliptic inputs. No eigenvalue counting or
rank-one expansion for the random inverse is included. -/
def SpectralTheory : Prop :=
  ∀ i : Cutoff, ∀ᵐ r ∂(restLaw φ W i : Measure FieldSample),
    Nonempty (Basis i r) ∧ Graph i r

theorem spectral_series (s : SpectralTheory φ W) (i : Cutoff) :
    ∀ᵐ r ∂(restLaw φ W i : Measure FieldSample), Nonempty (ResolventSeries i r) := by
  filter_upwards [s i, residual_real φ W i] with r h hr
  obtain ⟨⟨b⟩,hg⟩ := h
  exact b.series hr (eigenvalue_count b.u b.t i.strength i.ε r b.mem b.eig b.ordered)
    (b.regular hr hg)

theorem center_exists (s : SpectralTheory φ W) (i : Cutoff) :
    let w := weight (score ∘ physicalLaw φ W i)
    Integrable w ∧ Integrable (fun x => x * w x) ∧ 0 < ∫ x, w x :=
  center_well_defined φ W i (spectral_series φ W s i)

end Critical.Elliptic
