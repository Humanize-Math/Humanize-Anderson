import Critical.ShortProbeWeights

/-! The auxiliary scalar has a fixed tenth moment. The bad event
costs N^-5, precisely covering the ten inverse couplings. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

variable {N c C g : ℝ}

private theorem moment {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {E : Set Z} (he : MeasurableSet E) (hh : μ.real E ≤ (N⁻¹)^5)
    (hN : 1 ≤ N) (hg : 0 < g) (ht : 1 ≤ Real.sqrt N*g) (hC : 0 ≤ C)
    (F : Z → ℝ) (hi : Integrable (fun z => F z^10) μ) (hf : ∀ z, 0 ≤ F z)
    (hu : ∀ z, F z ≤ C/g)
    (hs : ∀ z ∉ E, F z ≤ C*cost N/g) :
    (∫ z, F z ^ 10 ∂μ) ≤ 2*C^10 * N^(1/100:ℝ) := by
  have hn := zero_lt_one.trans_le hN
  let A := C*cost N/g
  let B := C/g
  have ha : 0 ≤ A := by unfold A cost; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hl : ∀ z, F z ^10 ≤ A^10 + E.indicator (fun _ => B^10) z := by
    intro z
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (pow_le_pow_left₀ (hf z) (hu z) _).trans (le_add_of_nonneg_left (by positivity))
    rw [Set.indicator_of_not_mem hz,add_zero]
    exact pow_le_pow_left₀ (hf z) (hs z hz) _
  have hI := (integrable_const (μ := μ) (B^10)).indicator he
  refine (integral_mono hi ((integrable_const _).add hI) hl).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (A^10)) hI,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator he,setIntegral_const,smul_eq_mul]
  have hv : A^10 ≤ C^10 * N^(1/100:ℝ) := by
    have h₀ : A ≤ C * N^(1/1000:ℝ) := by
      have h₁ : g⁻¹ ≤ Real.sqrt N := (inv_le_iff_one_le_mul₀ hg).mpr ht
      rw [show A = C * (cost N*g⁻¹) by unfold A; ring]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁
        (Real.rpow_pos_of_pos hn (-499/1000:ℝ)).le).trans_eq ?_) hC
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hn]
      norm_num
    refine (pow_le_pow_left₀ ha h₀ 10).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hn.le]
    norm_num
  have hd : μ.real E * B^10 ≤ C^10 := by
    have h₁ : B ≤ C * Real.sqrt N := by
      rw [show B = C*g⁻¹ from div_eq_mul_inv _ _]
      exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ hg).mpr ht) hC
    refine (mul_le_mul hh (pow_le_pow_left₀ hb h₁ 10) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow,show (10:ℕ) = 2*5 from rfl,pow_mul (Real.sqrt N),Real.sq_sqrt hn.le,
      inv_pow,mul_left_comm,inv_mul_cancel₀ (by positivity : N^5 ≠ 0),mul_one]
  have ht := hd.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 1/100)))
  linarith only [hv,ht]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {D ξ a K : ℝ} {r : Record.Band φ W N D ξ a}
  (y : ShortAt r w) (h₁ : w ≤ 1)

local notation "d₀" => y.random hw h₁ z
local notation "ν₀" => (normalProduct P : Measure (Ω × ℝ))

def tenth (hc : 0 < c) (hC : 0 ≤ C)
    (hu : ∀ ω, Input hw h₁ z ((d₀).V ω) C c)
    {E : Set (Ω × ℝ)} (he : MeasurableSet E) (hh : (ν₀).real E ≤ (N⁻¹)^5)
    (hs : ∀ ω ∉ E, Input hw h₁ z ((d₀).V ω) (C*cost N) c)
    (hK : ShortTest.multiplier^5*(1+2*(C*factor c)^10) ≤ K) :
    y.Tenth hw h₁ z K where
  L := 2*(C*factor c)^10
  budget := hK
  estimate := by
    refine .of_forall fun x => ?_
    have hf := factor_nonneg c
    have hn := r.param.hn
    apply moment he hh hn r.p.g_positive r.p.coupling_scale (by positivity)
      (fun ω => y.scalarSample hw h₁ z (ω,x)) (y.scalar_tenth hw h₁ z x)
    · intro ω
      have hx := weight_pos hw x
      have hg := r.p.g_positive
      unfold scalarSample
      exact div_nonneg (by positivity) (mul_pos hx hg).le
    · exact fun ω => scalar hw z y h₁ hc hC (hu ω) x
    intro ω hω
    rw [mul_right_comm C (factor c)]
    exact scalar hw z y h₁ hc (by unfold cost; positivity) (hs ω hω) x

end Probe
end Critical.ShortTest.ShortAt
