import Critical.ThirdBudget
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Centering the actual short observation

On the exceptional set the quadratic observation is replaced by its
constant, linear and quadratic approximation. In particular nothing
requires the original inverse, or the observation itself, to have a
moment on that set. Centering costs at most 32 in the fifth moment
of the common envelope.
-/
noncomputable section
namespace Critical.Third
open MeasureTheory
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω]

def center (μ : Measure Ω) (X : Ω → ℝ) (ω : Ω) := X ω - ∫ x, X x ∂μ

/-- Only the remainder on the good set enters the estimates. -/
def remainder (X Q Z : Ω → ℝ) (E : Set Ω) (c : ℝ) : Ω → ℝ :=
  Eᶜ.indicator fun ω => Z ω - (c + X ω + Q ω)

def patched (X Q Z : Ω → ℝ) (E : Set Ω) (c : ℝ) (ω : Ω) :=
  c + X ω + Q ω + remainder X Q Z E c ω

omit [MeasurableSpace Ω] in
theorem patched_eq {X Q Z : Ω → ℝ} {E : Set Ω} {c : ℝ} {ω : Ω} (h : ω ∉ E) :
    patched X Q Z E c ω = Z ω := by
  rw [patched,remainder,Set.indicator_of_mem (Set.mem_compl h),add_sub_cancel]

omit [MeasurableSpace Ω] in
theorem patched_on {X Q Z : Ω → ℝ} {E : Set Ω} {c : ℝ} {ω : Ω} (h : ω ∈ E) :
    patched X Q Z E c ω = c + X ω + Q ω := by
  have hu : ω ∉ Eᶜ := fun h' => h' h
  rw [patched,remainder,Set.indicator_of_not_mem hu,add_zero]

/-- The measured quantities are not centered in the expansion or its
error estimate. Only the two contraction integrals use centered slots. -/
structure Raw (μ : Measure Ω) (X Q Z : Ω → ℝ) (E : Set Ω) (c g b N K b₀ : ℝ) : Prop where
  measurableX : Measurable X
  measurableQ : Measurable Q
  measurableZ : Measurable Z
  measurableE : MeasurableSet E
  positive : 0 < g
  rate : g^2 ≤ K/N
  leading : b₀/N ≤ b
  envelope : ∃ T : Ω → ℝ, Measurable T ∧ Integrable (fun ω => T ω^5) μ ∧
    (∫ ω, T ω^5 ∂μ) ≤ K*N^(1/100:ℝ) ∧
    ∀ᵐ ω ∂μ, 0 ≤ T ω ∧ |X ω| ≤ g*T ω ∧ |Q ω| ≤ g^2*T ω ∧
      (ω ∉ E → |Z ω-(c+X ω+Q ω)| ≤ N^(-1/50:ℝ)*g^2*T ω)
  signal : Signal (∫ ω, center μ X ω^3 ∂μ) (∫ ω, center μ X ω^2*center μ Q ω ∂μ)
    b (coefficient*b₀^2/16) N⁻¹

variable {μ : Measure Ω} {X Q Z T : Ω → ℝ} {E : Set Ω} {c g b N K b₀ : ℝ}

private theorem center_bound {a : ℝ} (hm : Measurable X) (hi : Integrable T μ)
    (h : ∀ᵐ ω ∂μ, |X ω| ≤ a*T ω) :
    Integrable X μ ∧ ∀ᵐ ω ∂μ, |center μ X ω| ≤ a*(T ω + ∫ x, T x ∂μ) := by
  have hn : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ a*T ω := by simpa only [Real.norm_eq_abs] using h
  have hx := (hi.const_mul a).mono' hm.aestronglyMeasurable hn
  have he : |∫ x, X x ∂μ| ≤ a * ∫ x, T x ∂μ := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul a) hn
  refine ⟨hx,?_⟩
  filter_upwards [h] with ω hw
  rw [center,mul_add]
  exact (abs_sub _ _).trans (add_le_add hw he)

variable [IsProbabilityMeasure μ]

private theorem envelope_bound (hm : Measurable T) (hi : Integrable (fun ω => T ω^5) μ)
    (ht : ∀ᵐ ω ∂μ, 0 ≤ T ω) :
    Integrable T μ ∧ Integrable (fun ω => (T ω + ∫ x, T x ∂μ)^5) μ ∧
    (∫ ω, (T ω + ∫ x, T x ∂μ)^5 ∂μ) ≤ 32 * ∫ ω, T ω^5 ∂μ := by
  have hT : Integrable T μ := by
    refine ((integrable_const (1:ℝ)).add hi).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ht] with ω hω
    rw [Real.norm_of_nonneg hω]
    change T ω ≤ 1 + T ω^5
    rcases le_total (T ω) 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (pow_nonneg hω _))
    · exact (le_self_pow₀ h (by decide : 5 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  let m := ∫ x, T x ∂μ
  have hm' : 0 ≤ m := integral_nonneg_of_ae ht
  have hc : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t^5) := convexOn_pow 5
  have hj : m^5 ≤ ∫ ω, T ω^5 ∂μ :=
    hc.map_integral_le (continuous_id.pow 5).continuousOn isClosed_Ici ht hT hi
  have hh : ∀ᵐ ω ∂μ, (T ω + m)^5 ≤ 16*(T ω^5 + m^5) := by
    filter_upwards [ht] with ω hω
    simpa only [show (2:ℝ)^(5-1:ℕ) = 16 by norm_num] using add_pow_le hω hm' 5
  have hu : Integrable (fun ω => 16*(T ω^5+m^5)) μ :=
    (hi.add (integrable_const _)).const_mul _
  have hv : Integrable (fun ω => (T ω+m)^5) μ := by
    refine hu.mono' ((hm.add measurable_const).pow_const 5).aestronglyMeasurable ?_
    filter_upwards [ht,hh] with ω hω hb
    rwa [Real.norm_of_nonneg (pow_nonneg (add_nonneg hω hm') _)]
  refine ⟨hT,hv,(integral_mono_ae hv hu hh).trans ?_⟩
  rw [integral_const_mul,integral_add hi (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul]
  linarith only [hj]

private theorem center_integral (hi : Integrable X μ) :
    (∫ ω, center μ X ω ∂μ) = 0 := by
  unfold center
  rw [integral_sub hi (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul,sub_self]

theorem Raw.centered (h : Raw μ X Q Z E c g b N K b₀) (hN : 0 < N) (hK : 0 < K) :
    Estimate μ (center μ X) (center μ Q) (center μ (patched X Q Z E c)) g b N (32*K) b₀ := by
  obtain ⟨T,hm,hi,hu,hw⟩ := h.envelope
  obtain ⟨hT,h₅,h₅'⟩ := envelope_bound hm hi (hw.mono fun _ hω => hω.1)
  have hr : Measurable (remainder X Q Z E c) :=
    (h.measurableZ.sub ((measurable_const.add h.measurableX).add h.measurableQ)).indicator
      h.measurableE.compl
  have hs : Measurable (patched X Q Z E c) :=
    ((measurable_const.add h.measurableX).add h.measurableQ).add hr
  have hb : ∀ᵐ ω ∂μ, |remainder X Q Z E c ω| ≤ N^(-1/50:ℝ)*g^2*T ω := by
    filter_upwards [hw] with ω hω
    by_cases he : ω ∈ E
    · have hnot : ω ∉ Eᶜ := fun h' => h' he
      rw [remainder,Set.indicator_of_not_mem hnot,abs_zero]
      exact mul_nonneg (by positivity) hω.1
    · rw [remainder,Set.indicator_of_mem (Set.mem_compl he)]
      exact hω.2.2.2 he
  obtain ⟨hX,hx⟩ := center_bound h.measurableX hT (hw.mono fun _ hω => hω.2.1)
  obtain ⟨hQ,hq⟩ := center_bound h.measurableQ hT (hw.mono fun _ hω => hω.2.2.1)
  obtain ⟨hR,hre⟩ := center_bound hr hT hb
  have hm' : 0 ≤ ∫ ω, T ω ∂μ := integral_nonneg_of_ae (hw.mono fun _ hω => hω.1)
  have hc := integrable_const (μ := μ) c
  have hS : Integrable (patched X Q Z E c) μ := ((hc.add hX).add hQ).add hR
  have eq (ω : Ω) : center μ (patched X Q Z E c) ω - center μ X ω - center μ Q ω =
      center μ (remainder X Q Z E c) ω := by
    simp only [center,patched]
    have hcX : Integrable (fun x => c+X x) μ := hc.add hX
    have hcQ : Integrable (fun x => c+X x+Q x) μ := hcX.add hQ
    rw [integral_add hcQ hR,integral_add hcX hQ,integral_add hc hX,
      integral_const,measureReal_univ_eq_one,one_smul]
    abel
  refine {
    measurableX := h.measurableX.sub measurable_const
    measurableQ := h.measurableQ.sub measurable_const
    measurableY := hs.sub measurable_const
    centered := center_integral hS
    positive := h.positive
    rate := h.rate.trans (div_le_div_of_nonneg_right (by linarith only [hK]) hN.le)
    leading := h.leading
    envelope := ⟨fun ω => T ω + ∫ x, T x ∂μ,hm.add measurable_const,h₅,?_,?_⟩
    signal := h.signal }
  · rw [mul_assoc]
    exact h₅'.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · filter_upwards [hw,hx,hq,hre] with ω ht₀ hx₀ hq₀ hr₀
    rw [eq]
    exact ⟨add_nonneg ht₀.1 hm',hx₀,hq₀,hr₀⟩

theorem Raw.estimate (h : Raw μ X Q Z E c g b N K b₀) (hN : 0 < N) (hK : 0 < K) :
    ∃ Y : Ω → ℝ, ∃ shift : ℝ, (∀ ω ∉ E, Z ω - shift = Y ω) ∧
      Estimate μ (center μ X) (center μ Q) Y g b N (32*K) b₀ := by
  refine ⟨center μ (patched X Q Z E c),∫ ω, patched X Q Z E c ω ∂μ,?_,h.centered hN hK⟩
  intro ω hω
  rw [center,patched_eq hω]

end Critical.Third
