import FixedMass.PhysicalNonlinearPointWeightedTail

/-! Weighted point remainders can be taken directly from their three
scalar readings on the common physical sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem centeredKernelStatistic_mul_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : ℝ) (F : Ω → ℝ) (p : Ω) :
    centeredKernelStatistic μ (fun x ↦ w*F x) p = w*centeredKernelStatistic μ F p := by
  rw [centeredKernelStatistic,centeredKernelStatistic,integral_const_mul,mul_sub]

theorem measureReal_abs_sub_gt_le_of_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X M Y : Ω → ℝ) (u v a b : ℝ)
    (hEarly : μ.real {ω | u < |M ω-X ω|} ≤ a) (hLate : μ.real {ω | v < |Y ω-M ω|} ≤ b) :
    μ.real {ω | u+v < |Y ω-X ω|} ≤ a+b := by
  have hSub : {ω | u+v < |Y ω-X ω|} ⊆ {ω | u < |M ω-X ω|} ∪ {ω | v < |Y ω-M ω|} := by
    intro ω hω
    rw [mem_union]
    by_contra! h
    have hω' : |Y ω-X ω| ≤ u+v := calc
      _ = |(M ω-X ω)+(Y ω-M ω)| := by congr 1; ring
      _ ≤ |M ω-X ω|+|Y ω-M ω| := abs_add _ _
      _ ≤ u+v := add_le_add (le_of_not_gt h.1) (le_of_not_gt h.2)
    exact (not_lt_of_ge hω') hω
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add hEarly hLate))

set_option maxHeartbeats 1300000 in
theorem eventually_measure_weighted_scalar_remainder_le_of_split
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (L z R : I → ℝ) (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (hR : ∀ i, 0 < R i) {B A strength : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hstrength : 0 < strength)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hScale : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (p k : ℕ) (u v a b : I → ℝ)
    (hError : ∀ᶠ i in l, u i+v i ≤ A*z i*((1+Real.log (L i))^p/Real.sqrt (L i)+
      z i*(1+|Real.log (z i)|)^k))
    (X M Y : ∀ i, UnitTorus → UnitTorus → Ω i → ℝ)
    (hEarly : ∀ᶠ i in l, ∀ x y, (μ i).real {ω | u i < |M i x y ω-X i x y ω|} ≤ a i)
    (hLate : ∀ᶠ i in l, ∀ x y, (μ i).real {ω | v i < |Y i x y ω-M i x y ω|} ≤ b i) :
    ∀ᶠ i in l, ∀ x y, dist x y/R i ≤ B*(1+|Real.log (z i)|) →
      let w := (1+dist x y/R i)^16
      (μ i).real {ω | z i/4 < |w*Y i x y ω-w*X i x y ω|} ≤ a i+b i := by
  let d (i : I) := B*(1+|Real.log (z i)|)
  let E (i : I) := (1+Real.log (L i))^p/Real.sqrt (L i)+z i*(1+|Real.log (z i)|)^k
  have hD (i : I) : 0 ≤ d i := by dsimp only [d]; positivity
  have hLim := (tendsto_weighted_smallThreshold_nonlinear_remainder L z d hL hz hB hstrength hk₀ hScale
    (Eventually.of_forall (fun i ↦ ⟨hD i,le_rfl⟩)) p k).const_mul A
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),hEarly,hLate,hError,
    hL.eventually_ge_atTop (1:ℝ),hz self_mem_nhdsWithin] with i hiLim hiE hiT hiErr hiL hiz
  intro x y hSep w
  have hzi : 0 < z i := hiz
  have hD₀ : 0 ≤ dist x y/R i := div_nonneg dist_nonneg (hR i).le
  have hW : 0 < w := pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hD₀) 16
  have hE₀ : 0 ≤ E i := by dsimp only [E]; have := Real.log_nonneg hiL; positivity
  have hBound : w*(u i+v i) ≤ z i/4 := by
    have hW' : w ≤ (1+d i)^16 := pow_le_pow_left₀ (add_nonneg zero_le_one hD₀) (add_le_add_left hSep 1) 16
    calc
      _ ≤ w*(A*z i*E i) := mul_le_mul_of_nonneg_left hiErr hW.le
      _ ≤ (1+d i)^16*(A*z i*E i) := mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = z i*(A*((1+d i)^16*E i)) := by
        generalize (1+d i)^16 = w₀
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hiLim.le hzi.le).trans_eq (by ring)
  have hSplit := measureReal_abs_sub_gt_le_of_split (μ i) (X i x y) (M i x y) (Y i x y)
    (u i) (v i) (a i) (b i) (hiE x y) (hiT x y)
  have hSub : {ω | z i/4 < |w*Y i x y ω-w*X i x y ω|} ⊆ {ω | u i+v i < |Y i x y ω-X i x y ω|} := by
    intro ω hω
    change z i/4 < |w*Y i x y ω-w*X i x y ω| at hω
    rw [← mul_sub,abs_mul,abs_of_pos hW] at hω
    exact lt_of_mul_lt_mul_left (hBound.trans_lt hω) hW.le
  exact (measureReal_mono hSub).trans hSplit

end FixedMass
