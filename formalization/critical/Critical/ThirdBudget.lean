import Critical.Third

/-!
# From a common fifth-moment envelope to the cubic test of §13

The two contraction errors are measured separately in units of N⁻².
A single envelope for the centered expansion controls both the mixed
terms and the fifth moment needed in the characteristic-function test.
All thresholds below are uniform in the probability space and the
random variables.
-/
noncomputable section
namespace Critical.Third
open MeasureTheory Filter Topology
set_option maxHeartbeats 950000

/-- Finite-scale bounds on the centered linear term X, quadratic term Q
and observed scalar Y. The envelope may depend on the scale and sample. -/
structure Estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Q Y : Ω → ℝ) (g b N K b₀ : ℝ) : Prop where
  measurableX : Measurable X
  measurableQ : Measurable Q
  measurableY : Measurable Y
  centered : (∫ ω, Y ω ∂μ) = 0
  positive : 0 < g
  rate : g^2 ≤ K/N
  leading : b₀/N ≤ b
  envelope : ∃ T : Ω → ℝ, Measurable T ∧ Integrable (fun ω => T ω^5) μ ∧
    (∫ ω, T ω^5 ∂μ) ≤ K*N^(1/100:ℝ) ∧
    ∀ᵐ ω ∂μ, 0 ≤ T ω ∧ |X ω| ≤ g*T ω ∧ |Q ω| ≤ g^2*T ω ∧
      |Y ω-X ω-Q ω| ≤ N^(-1/50:ℝ)*g^2*T ω
  signal : Signal (∫ ω, X ω^3 ∂μ) (∫ ω, X ω^2*Q ω ∂μ) b (coefficient*b₀^2/16) N⁻¹

variable {N K b₀ : ℝ}

/-- The slack between the exponents 1/50 and 1/100 pays for the
growth of the common envelope. -/
private structure Room (N K b₀ : ℝ) : Prop where
  pos : 0 < N
  rate : K/N ≤ (N^(-1/50:ℝ))^2
  small : N^(-1/50:ℝ) ≤ 1
  cubic : 23*K^2*(N^(-1/50:ℝ) + K*N^(-1/100:ℝ)) ≤ coefficient*b₀^2/4
  moment : 243*K*N^(-1/100:ℝ) ≤ 1
  fifth : 1600*(N⁻¹)^4 ≤ coefficient*b₀^2/2

private theorem eventual_room (K : ℝ) (hb : 0 < b₀) :
    ∀ᶠ N in atTop, Room N K b₀ := by
  have hp := mul_pos coefficient_pos (sq_pos_of_pos hb)
  have he : Tendsto (fun N : ℝ => N^(-1/50:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/50)
  have hu : Tendsto (fun N : ℝ => N^(-1/100:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/100)
  have hc := (he.add (hu.const_mul K)).const_mul (23*K^2)
  have hm := hu.const_mul (243*K)
  have hf := ((tendsto_inv_atTop_zero :
    Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0)).pow 4).const_mul 1600
  simp only [mul_zero,add_zero,zero_pow (by decide : 4 ≠ 0)] at hc hm hf
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds zero_lt_one),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 24/25)).eventually (eventually_ge_atTop K),
    hc.eventually (ge_mem_nhds (by positivity : 0 < coefficient*b₀^2/4)),
    hm.eventually (ge_mem_nhds zero_lt_one),
    hf.eventually (ge_mem_nhds (half_pos hp))] with N hN hη hK h₃ hm' h₅
  refine ⟨hN,?_,hη,h₃,hm',h₅⟩
  rw [div_le_iff₀ hN,sq,← Real.rpow_add hN,← Real.rpow_add_one hN.ne',
    show (-1/50:ℝ)+(-1/50)+1 = 24/25 by norm_num]
  exact hK

private theorem balance (hN : 0 < N) :
    N^(-1/50:ℝ) * N^(1/100:ℝ) = N^(-1/100:ℝ) := by
  rw [← Real.rpow_add hN]
  norm_num

private theorem third_le_fifth {t : ℝ} (ht : 0 ≤ t) : t^3 ≤ 1+t^5 := by
  rcases le_total t 1 with h | h
  · exact (pow_le_one₀ ht h).trans (le_add_of_nonneg_right (pow_nonneg ht _))
  · exact (pow_le_pow_right₀ h (by decide : 3 ≤ 5)).trans (le_add_of_nonneg_left zero_le_one)

private theorem domination {x q y g η t : ℝ} (hg : 0 < g) (hs : g ≤ η) (hη : η ≤ 1)
    (ht : 0 ≤ t) (hx : |x| ≤ g*t) (hq : |q| ≤ g^2*t) (hy : |y-x-q| ≤ η*g^2*t) :
    |x| ≤ t ∧ |q| ≤ t ∧ |y| ≤ (3*η)*t := by
  have hg' := hs.trans hη
  have hs' := (sq_le hg.le hg').trans hs
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hs ht)
  have hq' := hq.trans (mul_le_mul_of_nonneg_right hs' ht)
  have hb := mul_le_of_le_one_left ht hη
  refine ⟨hx'.trans hb,hq'.trans hb,?_⟩
  have h₁ := abs_add_le (y-x-q) q
  have h₂ := abs_add_le (y-x) x
  rw [sub_add_cancel] at h₁ h₂
  have he := hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hg.le.trans hs) (hs'.trans hη)) ht)
  linarith only [h₁,h₂,hx',hq',he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Q Y : Ω → ℝ} {g b : ℝ}

private theorem estimate_of_room (hK : 0 < K) (hb : 0 < b₀) (h : Room N K b₀)
    (e : Estimate μ X Q Y g b N K b₀) :
    Nonempty (Contractions μ Y N⁻¹ (coefficient*b₀^2/2)) ∧
    Integrable (fun ω => |Y ω|^5) μ ∧
    400*(N⁻¹)^4*(1+∫ ω, |Y ω|^5 ∂μ)^2 ≤ coefficient*b₀^2/2 := by
  let η := N^(-1/50:ℝ)
  have hN := h.pos
  have he : 0 < η := Real.rpow_pos_of_pos hN _
  have hs : g ≤ η := (sq_le_sq₀ e.positive.le he.le).mp (e.rate.trans h.rate)
  have ht : η ≤ 1 := h.small
  obtain ⟨T,hm,hi,hM,hw⟩ := e.envelope
  have h₃ : Integrable (fun ω => T ω^3) μ := by
    refine ((integrable_const (1:ℝ)).add hi).mono'
      (hm.pow_const 3).aestronglyMeasurable ?_
    filter_upwards [hw] with ω ho
    rw [Real.norm_of_nonneg (pow_nonneg ho.1 _)]
    exact third_le_fifth ho.1
  have h₃b : (∫ ω, T ω^3 ∂μ) ≤ 1+K*N^(1/100:ℝ) := by
    have hu : (∫ ω, T ω^3 ∂μ) ≤ ∫ ω, 1 + T ω^5 ∂μ :=
      integral_mono_ae h₃ ((integrable_const (1:ℝ)).add hi)
        (hw.mono fun _ ho => third_le_fifth ho.1)
    rw [integral_add (integrable_const _) hi,integral_const,measureReal_univ_eq_one,one_smul] at hu
    exact hu.trans (add_le_add le_rfl hM)
  have hh : ∀ᵐ ω ∂μ, |X ω| ≤ T ω ∧ |Q ω| ≤ T ω ∧ |Y ω| ≤ (3*η)*T ω :=
    hw.mono fun _ ho => domination e.positive hs ht ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have hy : ∀ᵐ ω ∂μ, |Y ω|^5 ≤ (243*η)*T ω^5 := by
    filter_upwards [hh,hw] with ω ho ho'
    refine (pow_le_pow_left₀ (abs_nonneg _) ho.2.2 5).trans ?_
    rw [mul_pow,mul_pow,show (3:ℝ)^5 = 243 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one he.le ht (by decide : 5 ≠ 0)) (by norm_num)) (pow_nonneg ho'.1 _)
  have hiY : Integrable (fun ω => |Y ω|^5) μ := by
    refine (hi.const_mul (243*η)).mono' (e.measurableY.abs.pow_const 5).aestronglyMeasurable ?_
    filter_upwards [hy] with ω ho
    rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine ⟨⟨{
    X := X
    Q := Q
    T := T
    g := g
    η := η
    K := K
    δ := coefficient*b₀^2/16
    b := b
    b₀ := b₀
    scale := by positivity
    mass := hb
    leading := by rw [← div_eq_mul_inv]; exact e.leading
    coupling := e.positive.le
    coupling_small := hs.trans ht
    rate := by rw [← div_eq_mul_inv]; exact e.rate
    error := he.le
    error_small := ht
    integrableX := ?_
    integrableQ := ?_
    integrableY := ?_
    integrableT := h₃
    expansion := hw
    signal := e.signal
    budget := ?_ }⟩,hiY,?_⟩
  · refine h₃.mono' (e.measurableX.pow_const 3).aestronglyMeasurable ?_
    filter_upwards [hh] with ω ho
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ho.1 _
  · refine h₃.mono' ((e.measurableX.pow_const 2).mul e.measurableQ).aestronglyMeasurable ?_
    filter_upwards [hh] with ω ho
    rw [Real.norm_eq_abs,abs_mul,abs_pow,pow_succ (T ω) 2]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ho.1 2) ho.2.1 (abs_nonneg _) (sq_nonneg _)
  · refine (h₃.const_mul ((3*η)^3)).mono' (e.measurableY.pow_const 3).aestronglyMeasurable ?_
    filter_upwards [hh] with ω ho
    rw [Real.norm_eq_abs,abs_pow,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ho.2.2 3
  · have hg := e.positive
    have hu : (3*η+20*g)*K^2*(∫ ω, T ω^3 ∂μ) ≤ coefficient*b₀^2/4 := by
      calc
        _ ≤ (3*η+20*g)*K^2*(1+K*N^(1/100:ℝ)) := mul_le_mul_of_nonneg_left h₃b (by positivity)
        _ ≤ (3*η+20*η)*K^2*(1+K*N^(1/100:ℝ)) := by gcongr
        _ = 23*K^2*(η+K*N^(-1/100:ℝ)) := by rw [← balance hN]; unfold η; ring
        _ ≤ _ := h.cubic
    linarith only [hu]
  · have hm' : (∫ ω, |Y ω|^5 ∂μ) ≤ 1 := by
      calc
        _ ≤ ∫ ω, 243*η*T ω^5 ∂μ := integral_mono_ae hiY (hi.const_mul _) hy
        _ = 243*η*(∫ ω, T ω^5 ∂μ) := integral_const_mul _ _
        _ ≤ 243*η*(K*N^(1/100:ℝ)) := mul_le_mul_of_nonneg_left hM (by positivity)
        _ = 243*K*N^(-1/100:ℝ) := by rw [← balance hN]; unfold η; ring
        _ ≤ _ := h.moment
    have hn : 0 ≤ ∫ ω, |Y ω|^5 ∂μ := integral_nonneg fun _ => by positivity
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) hm') 2)
      (by positivity : 0 ≤ 400*(N⁻¹)^4)).trans ((le_of_eq (by ring)).trans h.fifth)

/-- Uniform conversion of the two contractions and one fifth-moment
estimate into the complete input of the bounded characteristic test. -/
theorem eventual_estimate (hK : 0 < K) (hb : 0 < b₀) :
    ∀ᶠ N in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X Q Y : Ω → ℝ} {g b : ℝ}, Estimate μ X Q Y g b N K b₀ →
      Nonempty (Contractions μ Y N⁻¹ (coefficient*b₀^2/2)) ∧
      Integrable (fun ω => |Y ω|^5) μ ∧
      400*(N⁻¹)^4*(1+∫ ω, |Y ω|^5 ∂μ)^2 ≤ coefficient*b₀^2/2 := by
  filter_upwards [eventual_room K hb] with N h
  intro Ω _ μ _ X Q Y g b e
  exact estimate_of_room hK hb h e

end Critical.Third
