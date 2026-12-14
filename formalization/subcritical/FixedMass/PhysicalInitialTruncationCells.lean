import FixedMass.PhysicalInitialTruncationError
import FixedMass.NonlinearUnboundedSpatialMoments
import FixedMass.PhysicalCoarseMeshWeight

/-! Actual diagonal cell integrals of the initial truncation error and
their normalized, linear-in-order moment bound. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def physicalInitialTruncationCell (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε : ℝ)
    (ψ : C(UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) : ℝ :=
  ∫ x in S, ψ x*physicalInitialTruncationError φ W B strength ε ω x

theorem measurable_physicalInitialTruncationCell (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε : ℝ)
    (ψ : C(UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalInitialTruncationCell φ W B strength ε ψ S) := by
  have h := (ψ.continuous.measurable.comp measurable_snd).mul
    (measurable_physicalInitialTruncationError φ W B strength ε)
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure UnitTorus).restrict S)).measurable

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_integral_physicalInitialTruncationCell_pow_le
    (φ : UnitTorusMollifier) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength r H w : ℝ} (hε : 0 < ε),
      ε * (2 * (φ.radius + 3)) < 1 → 0 < r → 0 ≤ H → 0 ≤ w →
      ∀ (ψ : C(UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      (volume : Measure UnitTorus).real S ≤ (c*ε)^4 →
      (∀ x ∈ S, |ψ x| ≤ (H/r^2)*w) →
      let Z := physicalInitialTruncationCell φ W B strength ε ψ S
      (∫ ω, Z ω ∂P) = 0 ∧ ∀ n : ℕ,
        Integrable (fun ω ↦ |Z ω|^n) P ∧
        (∫ ω, |Z ω|^n ∂P) ≤ (C*H*(c*ε/r)^2*w*(coupling strength ε)^2*(n : ℝ))^n := by
  obtain ⟨C,hC,hMom⟩ := φ.exists_integral_physicalInitialTruncationError_pow_le hB hc
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ W ε strength r H w hε hClear hr hH hw ψ S hS hSize hψ Z
  let a := (c*ε)^2
  let g := coupling strength ε
  have ha : 0 < a := sq_pos_of_pos (mul_pos hc hε)
  let ν := (volume : Measure UnitTorus).restrict S
  haveI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((volume : Measure UnitTorus).restrict S))
  let ψS : UnitTorus → ℝ := S.indicator ψ
  let F (ω : Ω) (x : UnitTorus) := ψS x*(a*physicalInitialTruncationError φ W B strength ε ω x)
  have hF : Measurable (uncurry F) := by
    have hψS := ψ.continuous.measurable.indicator hS
    exact (hψS.comp measurable_snd).mul
      ((measurable_physicalInitialTruncationError φ W B strength ε).const_mul a)
  have hFsec (x : UnitTorus) (n : ℕ) :
      Integrable (fun ω ↦ |F ω x|^n) P ∧
      (∫ ω, |F ω x|^n ∂P) ≤ (((H/r^2)*w)*(C*g^2*(n : ℝ)))^n := by
    have hψS : |ψS x| ≤ (H/r^2)*w := by
      by_cases hx : x ∈ S
      · simpa only [ψS,indicator_of_mem hx] using hψ x hx
      · rw [show ψS x = 0 from indicator_of_not_mem hx _,abs_zero]
        positivity
    obtain ⟨hi,hb⟩ := hMom W (strength := strength) hε hClear x n
    have hFp (ω : Ω) : |F ω x|^n =
        |ψS x|^n*|a*physicalInitialTruncationError φ W B strength ε ω x|^n := by
      dsimp only [F]
      rw [abs_mul,mul_pow]
    simp_rw [hFp]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hψS _) hb
      (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (by positivity)
  have hSpatial (ω : Ω) : (∫ x, F ω x ∂ν) = a*Z ω := by
    change (∫ x, F ω x ∂ν) = a*(∫ x in S, ψ x*physicalInitialTruncationError φ W B strength ε ω x)
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hS fun x hx ↦ by
      simp only [F,ψS,indicator_of_mem hx]
      ring
  constructor
  · have hJ : Integrable (uncurry F) (P.prod ν) := by
      have h := integrable_prod_abs_pow_of_uniform_moments P ν F hF
        (show 0 ≤ ((H/r^2)*w)*(C*g^2*(1:ℝ)) by positivity) (n := 1) (fun x ↦ by
          simpa only [Nat.cast_one] using hFsec x 1)
      simp only [pow_one] at h
      exact h.mono' hF.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_of_eq (Real.norm_eq_abs _))
    have hz : (∫ ω, a*Z ω ∂P) = 0 := by
      simp_rw [← hSpatial]
      rw [integral_integral_swap hJ]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun x ↦ by
        change (∫ ω, F ω x ∂P) = 0
        simp only [F,integral_const_mul,integral_physicalInitialTruncationError_zero
          φ W hB.le strength hε x,mul_zero]
    rw [integral_const_mul,mul_eq_zero] at hz
    exact hz.resolve_left ha.ne'
  intro n
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨hi,hMom'⟩ := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments P ν F hF
    (show 0 ≤ ((H/r^2)*w)*(C*g^2*(n : ℝ)) by positivity) (Nat.pos_of_ne_zero hn) (fun x ↦ hFsec x n)
  have hRe (ω : Ω) : |Z ω|^n = (a⁻¹)^n*|∫ x, F ω x ∂ν|^n := by
    rw [hSpatial,abs_mul,abs_of_nonneg ha.le,← mul_pow,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  simp_rw [hRe]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hMom' (by positivity)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hV : ν.real univ ≤ (c*ε)^4 := by simpa only [ν,Measure.real_def,Measure.restrict_apply_univ] using hSize
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (by positivity)) (by positivity)).trans_eq ?_
  dsimp only [a,g]
  field_simp [hc.ne',hε.ne',hr.ne'] <;> ring

end FixedMass
