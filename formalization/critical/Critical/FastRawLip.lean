import Critical.FastRaw

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic}

open PAM4D TwoLoop.Return.Difference
local notation "I" => Grid 4
variable {F H : ℝ → I → ℝ} {V X T Y : ℝ → I → Ω → ℝ}

private def Lips (f : ℝ → ℝ) := ∃ L : ℝ≥0, LipschitzOnWith L f (Icc 0 1)

namespace Lips
variable {f g : ℝ → ℝ}

private theorem sub (h : Lips f) (h' : Lips g) : Lips (fun t => f t-g t) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨_,hL.sub hM⟩

private theorem add (h : Lips f) (h' : Lips g) : Lips (fun t => f t+g t) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨_,hL.add hM⟩

private theorem scale (h : Lips f) (c : ℝ) : Lips (fun t => c*f t) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨‖c‖₊*L,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.dist_le_mul s hs t ht) (abs_nonneg c)

private theorem div (h : Lips f) (c : ℝ) : Lips (fun t => f t/c) := by
  simpa only [div_eq_mul_inv,mul_comm _ c⁻¹] using h.scale c⁻¹

private theorem square (h : Lips f) : Lips (fun t => f t*f t) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨⟨2*C*L,by positivity⟩,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  have hx := hL.dist_le_mul _ hs _ ht
  change dist (f s*f s) (f t*f t) ≤ 2*C*L*dist s t
  rw [Real.dist_eq,← sq,← sq,sq_sub_sq,abs_mul,← Real.dist_eq (f s)]
  exact (mul_le_mul ((abs_add_le _ _).trans ((add_le_add (hC s hs)
    (hC t ht)).trans_eq (two_mul _).symm)) hx dist_nonneg
      (by positivity)).trans_eq (by ring)

end Lips

variable (μ)

private theorem variance_lip {f : ℝ → Ω → ℝ} (d : Row f) :
    Lips (fun s => ProbabilityTheory.variance (f s) μ) := by
  have h : Lips (fun s => ∫ z, f s z ∂μ) := ⟨_,d.mean_lip μ⟩
  have hh : Lips (fun s => ∫ z, f s z*f s z ∂μ) := ⟨_,d.square.mean_lip μ⟩
  obtain ⟨K,hK⟩ := hh.sub h.square
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [d.variance_eq hs,d.variance_eq ht]
  exact hK.dist_le_mul s hs t ht

private theorem ten_lip (h : ∀ k, Row (fun s => V s k)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s => ten (mean μ (V s))) (Icc 0 1) := by
  have he (k : I) : Lips (fun s => mean μ (V s) k) := ⟨_,(h k).mean_lip μ⟩
  have hc (i j : Fin 4) : Lips (fun s => cosine (mean μ (V s)) i j) :=
    ((he 0).sub (((he (direction i j)).add (he (-direction i j))).div 2)).div unit
  have hh (k : Fin 10) : ∃ L : ℝ≥0, LipschitzOnWith L
      (fun s => ten (mean μ (V s)) k) (Icc 0 1) := by
    change Lips _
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

theorem raw_lip (N : ℝ) (a : Kinetic) (h : ∀ k, Row (fun s => V s k)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun s => raw μ N a (V s)) (Icc 0 1) := by
  obtain ⟨A,hA⟩ := (variance_lip μ (h 0)).scale N
  obtain ⟨B,hB⟩ := ten_lip μ h
  exact ⟨_,hA.prodMk ((LipschitzWith.const a).lipschitzOnWith.add hB)⟩

end Critical.LinearFlow.Meter

