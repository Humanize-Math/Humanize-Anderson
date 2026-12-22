import Critical.FastRows
import Critical.StripRay

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N C D E : ℝ} {Y : Type} [PseudoMetricSpace Y] {U : Set Y}
  {F : Y → Grid 4 → Ω → ℝ}

theorem scalar_moment_change {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {X Y : Z → ℝ} {a L : ℝ} (ha : 0 ≤ a)
    (hx : Measurable X) (hy : Measurable Y) (hL : 0 ≤ L)
    (hb : ∀ z, |X z| ≤ L) (hc : ∀ z, |Y z| ≤ L)
    (hi : (∫ z, (X z - Y z)^2 ∂μ) ≤ a^2) :
    |(∫ z, X z ∂μ) - (∫ z, Y z ∂μ)| ≤ a ∧
    |variance X μ - variance Y μ| ≤ 4*L*a := by
  have hX : MemLp X 2 μ := MemLp.of_bound hx.aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hY : MemLp Y 2 μ := MemLp.of_bound hy.aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc z)
  have hx' := hX.integrable (by norm_num)
  have hy' := hY.integrable (by norm_num)
  have hΔ : (∫ z, |X z - Y z| ∂μ) ≤ a := by
    have hh := variance_nonneg (fun z => |X z-Y z|) μ
    rw [variance_def' (show MemLp (fun z => |X z-Y z|) 2 μ from (hX.sub hY).abs)] at hh
    simp only [Pi.pow_apply,sq_abs] at hh
    exact (sq_le_sq₀ (integral_nonneg (fun _ => abs_nonneg _)) ha).mp
      ((sub_nonneg.mp hh).trans hi)
  have hr : |(∫ z, X z ∂μ) - (∫ z, Y z ∂μ)| ≤ a := by
    rw [← integral_sub hx' hy',← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hΔ
  have hs : |(∫ z, (X z)^2 ∂μ) - (∫ z, (Y z)^2 ∂μ)| ≤ 2*L*a := by
    rw [← integral_sub hX.integrable_sq hY.integrable_sq,← Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (by positivity : 0 ≤ 2*L))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hx'.sub hy').abs.const_mul _) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans
      ((add_le_add (hb z) (hc z)).trans_eq (two_mul _).symm)) (abs_nonneg _)
  have h₁ : |∫ z, X z ∂μ| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (by simpa only [Real.norm_eq_abs] using
      (Filter.Eventually.of_forall hb : ∀ᵐ z ∂μ, |X z| ≤ L)) |>.trans_eq (by simp)
  have h₂ : |∫ z, Y z ∂μ| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (by simpa only [Real.norm_eq_abs] using
      (Filter.Eventually.of_forall hc : ∀ᵐ z ∂μ, |Y z| ≤ L)) |>.trans_eq (by simp)
  refine ⟨hr,?_⟩
  rw [variance_def' hX,variance_def' hY,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add hs ?_).trans_eq
    (show 2*L*a + 2*L*a = 4*L*a by ring))
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le ..).trans
    ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) hr (abs_nonneg _) (by positivity)


def HarmonicLip (U : Set Y) (f : Y → ℝ) : Prop := ∃ L, LipschitzOnWith L f U

namespace HarmonicLip

variable {f g : Y → ℝ}

private theorem sub (h : HarmonicLip U f) (h' : HarmonicLip U g) : HarmonicLip U (fun t => f t-g t) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨_,hL.sub hM⟩

private theorem add (h : HarmonicLip U f) (h' : HarmonicLip U g) : HarmonicLip U (fun t => f t+g t) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨_,hL.add hM⟩

private theorem scale (h : HarmonicLip U f) (c : ℝ) : HarmonicLip U (fun t => c*f t) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨‖c‖₊*L,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.dist_le_mul s hs t ht) (abs_nonneg c)

private theorem div (h : HarmonicLip U f) (c : ℝ) : HarmonicLip U (fun t => f t/c) := by
  simpa only [div_eq_mul_inv,mul_comm _ c⁻¹] using h.scale c⁻¹


end HarmonicLip

open TwoLoop.Return.Difference
omit [IsProbabilityMeasure μ] in
theorem harmonic_ten (he : ∀ k, HarmonicLip U (fun s => mean μ (F s) k)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s => ten (mean μ (F s))) U := by
  have hc (i j : Fin 4) : HarmonicLip U (fun s => cosine (mean μ (F s)) i j) :=
    ((he 0).sub (((he (direction i j)).add (he (-direction i j))).div 2)).div unit
  have hh (k : Fin 10) : ∃ L : ℝ≥0, LipschitzOnWith L
      (fun s => ten (mean μ (F s)) k) U := by
    change HarmonicLip U _
    simp only [ten,extract]
    split
    · exact hc _ _
    exact (((hc _ _).sub (hc _ _)).sub (hc _ _)).div 2
  choose L hL using hh
  refine ⟨∑ i, L i,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [dist_eq_norm,pi_norm_le_iff_of_nonempty]
  intro k
  rw [Pi.sub_apply,← dist_eq_norm]
  exact ((hL k).dist_le_mul s hs t ht).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.single_le_sum (f := L) (fun _ _ => zero_le _)
      (Finset.mem_univ _))) dist_nonneg)


theorem raw_harmonic (N : ℝ)
    (h : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ, 0 ≤ K ∧
      (∀ s ∈ U, Measurable (F s k) ∧ ∀ z, |F s k z| ≤ C) ∧
      (∀ s ∈ U, ∀ t ∈ U, (∫ z, (F s k z - F t k z)^2 ∂μ) ≤ K * dist s t ^ 2)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s => raw μ N 0 (F s)) U := by
  have hh (k : Grid 4) : HarmonicLip U (fun s => mean μ (F s) k) ∧
      HarmonicLip U (fun s => variance (F s k) μ) := by
    obtain ⟨C,hC,K,hK,h₁,h₂⟩ := h k
    have hu (s : Y) (hs : s ∈ U) (t : Y) (ht : t ∈ U) :=
      scalar_moment_change (μ:=μ) (show 0 ≤ Real.sqrt K * dist s t by positivity)
        (h₁ s hs).1 (h₁ t ht).1 hC (h₁ s hs).2 (h₁ t ht).2
        ((h₂ s hs t ht).trans_eq (by rw [mul_pow,Real.sq_sqrt hK]))
    refine ⟨⟨⟨Real.sqrt K,by positivity⟩,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩,
      ⟨⟨4*C*Real.sqrt K,by positivity⟩,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩⟩
    · exact (Real.dist_eq ..).trans_le (hu s hs t ht).1
    exact (Real.dist_eq ..).trans_le ((hu s hs t ht).2.trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨A,hA⟩ := (hh 0).2.scale N
  obtain ⟨B,hB⟩ := harmonic_ten fun k => (hh k).1
  exact ⟨_,hA.prodMk ((LipschitzWith.const (0:Kinetic)).lipschitzOnWith.add hB)⟩

end Critical.LinearFlow.Meter
