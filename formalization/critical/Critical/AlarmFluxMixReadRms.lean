import Critical.AlarmFluxMixSpatial
import Critical.AlarmFluxMixRowFirst

/-! A pointwise second-moment envelope controls the centered column
in rms with no loss of exponent. The test against its own centered
column removes the deterministic scalar exactly. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {X : Z → ℂ} {F : Z → UnitTorus → ℂ} {K H : ℝ} {c : ℂ}

theorem centered_rms {f : UnitTorus → ℝ}
    (hi : Integrable f) (hf : ∀ q, 0 < f q)
    (hx : CBound X K) (hc : (∫ z, X z ∂μ) = 0)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ z q, ‖F z q‖ ≤ H)
    (h₂ : ∀ q, (∫ z, ‖F z q‖^2 ∂μ) ≤ (f q)^2)
    (he : ∀ z, X z = (∫ q, F z q) - c) :
    (∫ z, ‖X z‖^2 ∂μ) ≤ (∫ q, f q)^2 := by
  let S := Real.sqrt (∫ z, ‖X z‖^2 ∂μ)
  have hs : S^2 = (∫ z, ‖X z‖^2 ∂μ) := Real.sq_sqrt (integral_nonneg (fun z => sq_nonneg _))
  have hs' : 0 ≤ S := Real.sqrt_nonneg _
  rw [← hs]
  rcases hs'.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  have hh : 0 ≤ H := by
    obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae μ) (fun _ => trivial)).exists
    exact (norm_nonneg _).trans (hb z 0)
  have hu : Integrable (fun a : Z × UnitTorus => F a.1 a.2 * conj (X a.1))
      (μ.prod volume) := by
    refine (integrable_const (H*K)).mono'
      (hm.mul (hx.conjugate.meas.comp measurable_fst)).aestronglyMeasurable (.of_forall ?_)
    intro a
    simp only [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hb _ _) (hx.size _) (norm_nonneg _) hh
  have ha : (∫ z, (∫ q, F z q * conj (X z)) ∂μ) = (S^2:ℝ) := by
    rw [hs,← integral_complex_ofReal]
    have hu' := (hx.product hx.conjugate).integrable (μ := μ)
    have hv := hx.conjugate.integrable (μ := μ)
    calc
      _ = ∫ z, X z*conj (X z) + c*conj (X z) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [integral_mul_const,← add_mul,show X z + c = ∫ q, F z q by rw [he z,sub_add_cancel]]
      _ = _ := by
        rw [integral_add hu' (hv.const_mul _),integral_const_mul,integral_conj,hc,
          map_zero,mul_zero,add_zero]
        apply integral_congr_ae
        filter_upwards with z
        simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [integral_integral_swap hu] at ha
  have hz : S^2 ≤ (∫ q, f q)*S := by
    rw [← integral_mul_const]
    have hn := congrArg norm ha
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hn
    rw [← hn]
    refine norm_integral_le_of_norm_le (hi.mul_const S) (.of_forall ?_)
    intro q
    have hF : CBound (fun z => F z q) H :=
      ⟨hm.comp (measurable_id.prodMk measurable_const),hh,fun _ => hb _ _⟩
    exact column_product hF hx (hf q) h (h₂ q) hs.ge
  rw [sq] at hz
  exact pow_le_pow_left₀ hs' (le_of_mul_le_mul_right hz h) _

theorem read_rms :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
      {w A H K : ℝ} {F : Z → Test} {X : Z → ℂ} {c : ℂ}, 0 < w → 0 < A →
      Measurable (joint F) → (∀ z p q, |F z (p,q)| ≤ H) →
      (∀ p q, (∫ z, |envelopeAt F id w p q z|^2 ∂ν) ≤ A^2) →
      ∀ p, CBound X K → (∫ z, X z ∂ν) = 0 → (∀ z, X z = readRow p (F z) - c) →
      (∫ z, ‖X z‖^2 ∂ν) ≤ (C*A/w^2)^2 := by
  obtain ⟨C,hC,h⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨C+1,by positivity,?_⟩
  intro Z _ ν _ w A H K F X c hw hA hm hb he p hx hc hX
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  let W (q : UnitTorus) := physicalNonlinearWeight w (dist p q)
  have hi : Integrable W :=
    ((continuous_physicalNonlinearWeight_dist hw).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hp (q) : 0 < A/w^6*W q := by unfold W physicalNonlinearWeight; positivity
  have hf : Measurable (fun z : Z × UnitTorus => (F z.1 (p,z.2):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  refine (centered_rms (F := fun z q => (F z (p,q):ℂ)) (H := H)
    (hi.const_mul (A/w^6)) hp hx hc hf ?_ ?_ hX).trans ?_
  · intro z q
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb z p q
  · intro q
    simp only [Complex.norm_real,Real.norm_eq_abs]
    have hh := he p q
    let B := w^6*(1+dist p q/w)^16
    have hb' : 0 < B := by unfold B; positivity
    have eq (z : Z) : |envelopeAt F id w p q z|^2 = B^2*|F z (p,q)|^2 := by
      change |B * F z (p,q)|^2 = _
      rw [abs_mul,abs_of_pos hb',mul_pow]
    simp_rw [eq] at hh
    rw [integral_const_mul] at hh
    unfold W physicalNonlinearWeight
    rw [← div_eq_mul_inv,div_div,div_pow]
    exact (le_div_iff₀' (sq_pos_of_pos hb')).mpr hh
  apply pow_le_pow_left₀ (integral_nonneg fun q => (hp q).le)
  rw [integral_const_mul]
  have hu : C*w^4 ≤ (C+1)*w^4 := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((h hw p).trans hu) (by positivity : 0 ≤ A/w^6)).trans_eq
    (by field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
