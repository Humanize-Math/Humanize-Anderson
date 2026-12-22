import Critical.AlarmPlateCover
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Compact Lipschitz cutoffs and local determination of the sign of
an integrable density from tests against their squares. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


structure Lens where
  cut : Coordinates 4 → ℝ
  lip : ∃ K : ℝ≥0, LipschitzWith K cut
  compact : HasCompactSupport cut
  range : ∀ x, cut x ∈ Set.Icc (0:ℝ) 1

namespace Lens

theorem continuous (b : Lens) : Continuous b.cut :=
  b.lip.choose_spec.continuous

def cone {s : Set (Coordinates 4)} (hs : IsCompact s) (h : s.Nonempty)
    {r : ℝ} (hr : 0 < r) : Lens where
  cut x := max (1-r*infDist x s) 0
  lip := by
    refine ⟨⟨r,hr.le⟩,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have he := (lipschitz_infDist_pt s).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at he
    rw [show (1-r*infDist x s)-(1-r*infDist y s) = -(r*(infDist x s-infDist y s)) by ring,
      abs_neg,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left he hr.le
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact (hs.cthickening (r:=1/r))
    intro x hx
    obtain ⟨y,hy,he⟩ := hs.exists_infDist_eq_dist h x
    refine mem_cthickening_of_dist_le x y _ s hy ((le_div_iff₀ hr).mpr ?_)
    by_contra! hgt
    exact hx (max_eq_right (by rw [he]; linarith))
  range x := ⟨le_max_right _ _,max_le (sub_le_self _
    (mul_nonneg hr.le infDist_nonneg)) zero_le_one⟩

theorem cone_one {s : Set (Coordinates 4)} (hs : IsCompact s) (h : s.Nonempty)
    {r : ℝ} (hr : 0 < r) {x : Coordinates 4} (hx : x ∈ s) :
    (cone hs h hr).cut x = 1 := by
  simp [cone,infDist_zero_of_mem hx]

theorem cone_zero {s : Set (Coordinates 4)} (hs : IsCompact s) (h : s.Nonempty)
    {r : ℝ} (hr : 0 < r) {x : Coordinates 4} (hx : 1 ≤ r*infDist x s) :
    (cone hs h hr).cut x = 0 := max_eq_right (sub_nonpos.mpr hx)

theorem compact_sign {F : Coordinates 4 → ℝ} (hF : Integrable F)
    (h : ∀ b : Lens, 0 ≤ ∫ x, b.cut x ^ 2 * F x)
    {s : Set (Coordinates 4)} (hs : IsCompact s) (hu : s.Nonempty) :
    0 ≤ ∫ x in s, F x := by
  let c (n : ℕ) := cone hs hu (by positivity : 0 < (n:ℝ)+1)
  have he (x : Coordinates 4) :
      ∀ᶠ n in atTop, (c n).cut x ^ 2 * F x = s.indicator F x := by
    by_cases hx : x ∈ s
    · exact .of_forall fun n => by
        unfold c
        rw [cone_one hs hu _ hx,one_pow,one_mul,Set.indicator_of_mem hx]
    · have hp := (hs.isClosed.not_mem_iff_infDist_pos hu).mp hx
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1/infDist x s))] with n hn
      have hh := (div_le_iff₀ hp).mp (hn.trans (lt_add_one _).le)
      unfold c
      rw [cone_zero hs hu _ hh,zero_pow (by decide : 2 ≠ 0),zero_mul,Set.indicator_of_not_mem hx]
  have hl : Tendsto (fun n => ∫ x, (c n).cut x ^ 2 * F x) atTop (𝓝 (∫ x in s, F x)) := by
    rw [← integral_indicator hs.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => ((c n).continuous.aestronglyMeasurable.pow 2).mul hF.1) hF.norm ?_
      (.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono fun _ hx => hx.symm))
    intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ ((c n).range x).1 ((c n).range x).2)
  exact ge_of_tendsto' hl (fun n => h (c n))

theorem sign {F : Coordinates 4 → ℝ} (hF : Integrable F) (hm : Measurable F)
    (h : ∀ b : Lens, 0 ≤ ∫ x, b.cut x ^ 2 * F x) :
    ∀ᵐ x ∂volume, 0 ≤ F x := by
  rw [ae_const_le_iff_forall_lt_measure_zero]
  intro a ha
  by_contra hn
  obtain ⟨s,hsub,hs,hh⟩ := (measurableSet_le hm (measurable_const (a:=a))).exists_lt_isCompact
    (μ:=volume) (pos_iff_ne_zero.mpr hn)
  have ht := hs.measure_lt_top (μ:=volume)
  have hu : 0 < (volume : Measure (Coordinates 4)).real s :=
    ENNReal.toReal_pos hh.ne' ht.ne
  have hx : (∫ x in s, F x) ≤ ∫ _ in s, a :=
    setIntegral_mono_on hF.integrableOn (integrableOn_const.mpr (Or.inr ht))
      hs.measurableSet (fun _ hx => hsub hx)
  rw [setIntegral_const,smul_eq_mul] at hx
  exact not_le_of_gt (hx.trans_lt (mul_neg_of_pos_of_neg hu ha))
    (compact_sign hF h hs (nonempty_of_measure_ne_zero hh.ne'))

end Lens
end Critical.Shield.Alarm
