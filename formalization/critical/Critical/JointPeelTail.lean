import Critical.JointPeelMoment
import Critical.JointOffRoughGrid

/-! A Gaussian upper window at the shorter heat time implies one at
twice the time. The larger time bound is uniform in both spatial variables. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Filter Set Function
open scoped FixedMass Topology InnerProductSpace NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000



variable {A b a D f z₁ w t L : ℝ}

theorem KernelCost.supremum {ht : 0 < t} {V : UnitTorusOperator} (h : KernelCost ht w A b V)
    (hw : 0 < w) (hA : 0 ≤ A) (hb : 0 < b) (x : UnitTorus) :
    physicalRoughKernelSupremum ht w V x ≤ A*loss b := by
  refine (physicalRoughKernelSupremum_le_iff ht hw V x).mpr ?_
  intro u _ v
  have hh := (h u v).trans (mul_le_mul_of_nonneg_left (edge_polynomial hb hw u v) hA)
  rw [physicalNonlinearWeight,← mul_assoc,← div_eq_mul_inv] at hh
  rw [physicalRoughKernelEnvelope,mul_right_comm]
  exact (le_div_iff₀ (by positivity)).mp hh

private theorem threshold_transfer {B M : ℝ} (hf : 0 < f) (hB : 0 ≤ B)
    (hM : 0 < M) (hL : 1 ≤ L) {z : ℝ}
    (hz : roughThreshold (8*((1+B)*f+M)) L 4 ≤ z) :
    roughThreshold f L 4 ≤ z ∧ 4*(B*roughThreshold f L 4) ≤ 3*z/4 ∧
    4*(M/Real.sqrt L) ≤ 3*z/4 := by
  have hp := (threshold hf hL).le
  have hl := zero_lt_one.trans_le hL
  have hm : M/Real.sqrt L ≤ roughThreshold M L 4 := by
    refine le_trans (b := M*L^(-1/2:ℝ)) ?_ ?_
    · rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hl.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]
    · exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hL)))
  have he : roughThreshold (8*((1+B)*f+M)) L 4 =
      8*(roughThreshold f L 4 + B*roughThreshold f L 4 + roughThreshold M L 4) := by
    unfold roughThreshold
    ring
  rw [he] at hz
  have hp' := mul_nonneg hB hp
  have hp'' := div_nonneg hM.le (Real.sqrt_nonneg L)
  constructor
  · linarith only [hp,hp',hp'',hz,hm]
  constructor <;> linarith only [hp,hp',hp'',hz,hm]

theorem double_window (hA : 0 ≤ A) (hb : 0 < b) (hf : 0 < f)
    (hz₁ : 0 < z₁) (ha : 0 < a) :
    ∃ F c : ℝ, 0 < F ∧ 0 < c ∧
    ∀ {w t L : ℝ}, 0 < w → ∀ ht : 0 < t, t ≤ w^2 → 1 ≤ L →
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator}, (∀ u, Measurable fun z => V z u) →
      (∀ u, KernelCost ht w A b (V u)) →
      RoughWindow μ V ht w L (roughThreshold f L 4) z₁ a 1 →
      ∀ K, SmallPoints μ V (add_pos ht ht) w L (roughThreshold F L 4) z₁ K c := by
  obtain ⟨B,hB,he⟩ := peel_moment
  obtain ⟨C,hC,h⟩ := window (mul_nonneg hA (loss_nonneg b)) hz₁ ha (le_refl 1)
  let M := 1+B*C
  have hM : 0 < M := by unfold M; positivity
  let c := Real.log 2/(32*M^2)*(3/4)^2
  have hc : 0 < c := by
    unfold c
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  refine ⟨8*((1+B)*f+M),c,by positivity,hc,?_⟩
  intro w t L hw ht hs hL Z _ μ _ V hm hk hp K z hz x y _
  obtain ⟨hu,hz',hz''⟩ := threshold_transfer hf hB hM hL hz.1
  let X (u : Z) := physicalRoughKernelEnvelope (add_pos ht ht) w (V u) x y
  have hl := zero_lt_one.trans_le hL
  have hX : Measurable X := by
    have hY : Measurable (fun u => physicalHeatSmoothedKernel (add_pos ht ht) (V u) (x,y)) :=
      (innerSL ℂ (physicalHeatVector (add_pos ht ht) x)).measurable.comp (hm _)
    exact measurable_const.mul hY.norm
  have hX₀ (u : Z) : 0 ≤ X u := by unfold X physicalRoughKernelEnvelope; positivity
  have hsup (u : Z) (x : UnitTorus) := (hk u).supremum hw hA hb x
  have hXmom (p : ℕ) (hn : 0 < p) :
      eLpNorm X p μ ≤ ENNReal.ofReal (B*roughThreshold f L 4+(M/Real.sqrt L)*Real.sqrt p) := by
    let d := roughThreshold f L 4 + C*Real.sqrt p/Real.sqrt L
    have hd : 0 ≤ d := add_nonneg (threshold hf hL).le (by positivity)
    have hmo (v : UnitTorus) : eLpNorm (fun u => physicalRoughKernelSupremum ht w (V u) v) p μ
        ≤ ENNReal.ofReal d := by
      have hh := h ht hw hl (threshold hf hL).le (hu.trans hz.2) hm hp v p hn
      simp only [row,min_eq_right (hsup _ _)] at hh
      exact (eLpNorm_nonneg_nat_le_iff μ
        (fun u => physicalRoughKernelSupremum_nonneg ht hw (V u) v) hd hn hh.1).mpr hh.2
    refine (he hw ht hs hm hd hsup hn hmo x y).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      B*d = B*roughThreshold f L 4+(B*C/Real.sqrt L)*Real.sqrt p := by unfold d; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) _
  have hx := gaussian_tail_of_uniform_moments μ hX hX₀ (div_pos hM (Real.sqrt_pos.mpr hl))
    hXmom hz' hz''
  have hy : -(Real.log 2/32)*(3*z/4/(M/Real.sqrt L))^2 = -(c*L*z^2) := by
    unfold c
    have hsl := Real.sqrt_pos.mpr hl
    field_simp
    rw [mul_pow,Real.sq_sqrt hl.le]
    ring
  rw [hy] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
    (by rw [ofReal_measureReal (measure_ne_top _ _)]; exact hx)

end Critical.Shield.Alarm.OffBall.Source
