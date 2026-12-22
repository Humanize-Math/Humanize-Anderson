import Critical.AlarmScaleActual
import FixedMass.PhysicalHeatFirstDifferenceL1

/-! Total variation of a product heat kernel under displacement of
its four input endpoints. The constants are independent of scale. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairProductProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {I : Type} [Fintype I] {t w C D : ℝ}

def channel (t : ℝ) (x y : Ends I) := ∏ i, torusHeatKernel 1 t (x i,y i)

theorem channel_cont (ht : 0 < t) :
    Continuous (uncurry (channel (I := I) t)) := by
  refine continuous_finset_prod _ fun i _ =>
    (physicalHeatKernelContinuous _ ht).continuous.comp ?_
  exact ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)

theorem leg_mass (ht : 0 < t) (u : UnitTorus) :
    (∫ x, ‖torusHeatKernel 1 t (x,u)‖) = 1 := by
  have he (x : UnitTorus) : ‖torusHeatKernel 1 t (x,u)‖ = compactTorusHeat4 1 t (x-u) := by
    rw [torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg]
    exact periodHeat4Real_nonneg _ _ _
  simp only [he,integral_sub_right_eq_self,compactTorusHeat4_mass _ ht]

theorem leg_int (ht : 0 < t) (u : UnitTorus) :
    Integrable (fun x => ‖torusHeatKernel 1 t (x,u)‖) volume :=
  ((physicalHeatKernelContinuous _ ht).continuous.comp
    (continuous_id.prodMk continuous_const)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem leg_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ u v : UnitTorus,
      (∫ x, ‖torusHeatKernel 1 (1/16*w^2) (x,u) - torusHeatKernel 1 (1/16*w^2) (x,v)‖) ≤
        C*(dist u v/w) := by
  obtain ⟨B,hB,h⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le
    (by norm_num : (0:ℝ) < 1/16)
  refine ⟨max B 2,by positivity,?_⟩
  intro w hw hu u v
  let t : ℝ := 1/16*w^2
  have ht : 0 < t := by unfold t; positivity
  by_cases hv : dist v u ≤ w
  · have hl : 2*Real.sqrt (4*(1/16)) ≤ 1/w := by
      refine le_trans ?_ ((le_div_iff₀ hw).mpr (by rw [one_mul]; exact hu) : (1:ℝ) ≤ 1/w)
      have hs := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*(1/16) ≤ (1/2:ℝ)^2 by norm_num)
      linarith only [hs]
    letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
    rw [dist_comm u v]
    refine le_trans (le_of_eq ?_) ((h hw hl v u hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    apply integral_congr_ae
    filter_upwards with x
    rw [torusHeatKernel,torusHeatKernel,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← compactTorusHeat4_neg 1 _ (x-u),
      ← compactTorusHeat4_neg 1 _ (x-v),neg_sub,neg_sub]
  · have hd : 1 ≤ dist u v / w := by rw [dist_comm,one_le_div hw]; exact (not_le.mp hv).le
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((leg_int ht u).add (leg_int ht v)) (.of_forall fun _ => norm_sub_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (leg_int ht u) (leg_int ht v),leg_mass ht,leg_mass ht]
    exact le_trans (by norm_num : (1:ℝ)+1 ≤ 2) ((le_max_right B 2).trans
      (le_mul_of_one_le_right (by positivity) hd))

theorem channel_one (ht : 0 < t) (y : Ends I) (i : I × Bool) (u : UnitTorus) :
    (∫ x, ‖channel t x y-channel t x (update y i u)‖) =
      ∫ x, ‖torusHeatKernel 1 t (x,y i)-torusHeatKernel 1 t (x,u)‖ := by
  let f (j : I × Bool) (x : UnitTorus) :=
    if j = i then ‖torusHeatKernel 1 t (x,y i)-torusHeatKernel 1 t (x,u)‖
      else ‖torusHeatKernel 1 t (x,y j)‖
  have he (x : Ends I) : ‖channel t x y-channel t x (update y i u)‖ = ∏ j, f j (x j) := by
    have hu := Finset.mem_univ i
    have hu' : (∏ j ∈ Finset.univ.erase i, torusHeatKernel 1 t (x j,update y i u j)) =
        ∏ j ∈ Finset.univ.erase i, torusHeatKernel 1 t (x j,y j) := by
      exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    unfold channel
    rw [← Finset.mul_prod_erase _ _ hu,← Finset.mul_prod_erase _
      (fun j => torusHeatKernel 1 t (x j,update y i u j)) hu,hu',update_self,← sub_mul,norm_mul,
      norm_prod,← Finset.mul_prod_erase _ (fun j => f j (x j)) hu]
    refine congrArg₂ (· * ·) (by simp [f]) (Finset.prod_congr rfl fun j hj => ?_)
    exact (if_neg (Finset.ne_of_mem_erase hj)).symm
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod _ f,Finset.prod_eq_single i]
  · simp [f]
  · intro j _ hj
    simpa only [f,if_neg hj] using leg_mass ht (y j)
  · simp

theorem channel_move (ht : 0 < t) (u : UnitTorus) (hD : 0 ≤ D)
    (s : Finset (I × Bool)) (y : Ends I)
    (hs : ∀ i ∉ s, y i = u)
    (hd : ∀ i, (∫ x, ‖torusHeatKernel 1 t (x,y i)-torusHeatKernel 1 t (x,u)‖) ≤ D) :
    (∫ x, ‖channel t x y-channel t x (fun _ => u)‖) ≤ s.card*D := by
  letI : BorelSpace (Ends I) := ends_borel
  have hi (a b : Ends I) : Integrable (fun x => ‖channel t x a-channel t x b‖) volume :=
    (((channel_cont ht).comp (continuous_id.prodMk continuous_const)).sub
      ((channel_cont ht).comp (continuous_id.prodMk continuous_const))).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  induction s using Finset.induction_on generalizing y with
  | empty =>
    have hy : y = fun _ => u := funext fun i => hs i (by simp)
    simp [hy]
  | @insert i s h ih =>
    let z := update y i u
    have hz (j) (hj : j ∉ s) : z j = u := by
      by_cases he : j = i
      · simp [z,he]
      · rw [show z j = y j from update_of_ne he _ _]
        exact hs j (by simp [hj,he])
    have hd' (j) : (∫ x, ‖torusHeatKernel 1 t (x,z j)-torusHeatKernel 1 t (x,u)‖) ≤ D := by
      by_cases he : j = i
      · simpa [he,z] using hD
      · rw [show z j = y j from update_of_ne he _ _]
        exact hd j
    let a : Ends I := fun _ => u
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((hi y z).add (hi z a)) (.of_forall fun x => norm_sub_le_norm_sub_add_norm_sub _
        (channel t x z) _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi y z) (hi z a),Finset.card_insert_of_not_mem h,Nat.cast_add,Nat.cast_one]
    exact (add_le_add ((channel_one ht y i u).trans_le (hd i)) (ih z hz hd')).trans_eq (by ring)

end Critical.Shield.Alarm.Mass.Force.PairHeat
