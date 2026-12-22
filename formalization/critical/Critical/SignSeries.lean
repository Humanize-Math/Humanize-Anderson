import Critical.SignMatrix
import Critical.Sign

/-! Limit of the finite sign tests. Dominated convergence is only used
with the kernel held fixed. No integrability of its norm in the original
noise is required. -/
noncomputable section
namespace Critical.SignMatrix
open MeasureTheory Filter Topology Finset
set_option maxHeartbeats 850000

variable {I J Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (X : System I Ω) (Y : System J Ξ) (a : I × J → ℝ)

def series (z : Ω × Ξ) := ∑' p, coeff X Y a p z

theorem series_lim (ha : Summable (fun p => ‖a p‖)) (z : Ω × Ξ) :
    Tendsto (fun s => partialSum X Y a s z) atTop (𝓝 (series X Y a z)) :=
  (show Summable (fun p => coeff X Y a p z) from
    Summable.of_norm_bounded _ ha fun p => (coeff_norm X Y a p z).le).hasSum

theorem partial_dom (ha : Summable (fun p => ‖a p‖)) (s : Finset (I × J)) (z : Ω × Ξ) :
    ‖partialSum X Y a s z‖ ≤ ∑' p, ‖a p‖ :=
  (partial_bound X Y a s z).trans (ha.sum_le_tsum _ (fun _ _ => norm_nonneg _))

variable [Countable I] [Countable J]

theorem int_series (ha : Summable (fun p => ‖a p‖)) (k : ℕ) :
    Integrable (fun z => series X Y a z ^ k) (joint X Y) := by
  have hm : Measurable (series X Y a) :=
    measurable_of_tendsto_metrizable' atTop (measurable_partial X Y a)
      (tendsto_pi_nhds.mpr (series_lim X Y a ha))
  refine (integrable_const ((∑' p, ‖a p‖)^k)).mono' (hm.pow_const k).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_of_tendsto (series_lim X Y a ha z).norm (.of_forall fun s => partial_dom X Y a ha s z)) _

theorem moment_lim (ha : Summable (fun p => ‖a p‖)) (k : ℕ) :
    Tendsto (fun s : Finset I × Finset J =>
      ∫ z, (partialSum X Y a (s.1 ×ˢ s.2) z)^k ∂joint X Y)
      atTop (𝓝 (∫ z, (series X Y a z)^k ∂joint X Y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' p, ‖a p‖)^k)
    (.of_forall fun s => ((measurable_partial X Y a _).pow_const k).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun z => ?_) (integrable_const _)
    (.of_forall fun z => ((series_lim X Y a ha z).comp tendsto_finset_prod_atTop).pow k)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (partial_dom X Y a ha _ z) _

theorem moments (ha : Summable (fun p => ‖a p‖)) {r : ℝ} (hr : r^2 ≤ ∑' p, (a p)^2) :
    ProbeMoments (joint X Y) (series X Y a) r 9 := by
  classical
  have hsq : Summable (fun p => (a p)^2) := by
    refine (ha.mul_left (∑' p, ‖a p‖)).of_nonneg_of_le (fun _ => sq_nonneg _) fun p => ?_
    have he := ha.le_tsum p (fun _ _ => norm_nonneg _)
    rw [← sq_abs, sq, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hc : Tendsto (fun s : Finset I × Finset J => ∑ p ∈ s.1 ×ˢ s.2, (a p)^2)
      atTop (𝓝 (∑' p, (a p)^2)) := hsq.hasSum.comp tendsto_finset_prod_atTop
  have h₂ : (∫ z, series X Y a z ^ 2 ∂joint X Y) = ∑' p, (a p)^2 :=
    tendsto_nhds_unique (moment_lim X Y a ha 2)
      (hc.congr' (.of_forall fun s => (second X Y a s.1 s.2).symm))
  refine ⟨int_series X Y a ha 2,int_series X Y a ha 4,hr.trans_eq h₂.symm,?_⟩
  rw [h₂]
  exact le_of_tendsto_of_tendsto (moment_lim X Y a ha 4) ((hc.pow 2).const_mul 9)
    (.of_forall fun s => fourth X Y a s.1 s.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : I × J → E →L[ℝ] ℝ) (hL : Summable (fun p => ‖L p‖))

omit [MeasurableSpace E] [BorelSpace E] [Countable I] [Countable J] in
theorem summable_eval (h : Summable (fun p => ‖L p‖)) (v : E) :
    Summable (fun p => ‖L p v‖) :=
  (h.mul_right ‖v‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (L p).le_opNorm _)

def test (v : E) (z : Ω × Ξ) := series X Y (fun p => L p v) z

include hL in
theorem test_meas : Measurable (Function.uncurry (test X Y L)) := by
  let f (s : Finset (I × J)) (w : E × Ω × Ξ) :=
    partialSum X Y (fun p => L p w.1) s w.2
  refine measurable_of_tendsto_metrizable' (f := f) atTop (fun s => ?_)
    (tendsto_pi_nhds.mpr fun w => series_lim X Y _ (summable_eval L hL w.1) w.2)
  exact Finset.measurable_sum _ fun p _ =>
    (((L p).continuous.measurable.comp measurable_fst).mul
      ((X.meas _).comp (measurable_fst.comp measurable_snd))).mul
      ((Y.meas _).comp (measurable_snd.comp measurable_snd))

include hL in
omit [MeasurableSpace E] [BorelSpace E] [Countable I] [Countable J] in
theorem linear (z : Ω × Ξ) :
    ∃ f : E →L[ℝ] ℝ, ∀ v, test X Y L v z = f v := by
  let g (s : Finset (I × J)) (v : E) := partialSum X Y (fun p => L p v) s z
  have ht (v : E) : Tendsto (fun s => g s v) atTop (𝓝 (test X Y L v z)) :=
    series_lim X Y _ (summable_eval _ hL v) z
  let B : E →ₗ[ℝ] ℝ := {
    toFun := fun v => test X Y L v z
    map_add' := fun v w => by
      exact tendsto_nhds_unique (ht _) (((ht v).add (ht w)).congr'
        (.of_forall fun s => by simp [g, partialSum,coeff,add_mul, Finset.sum_add_distrib]))
    map_smul' := fun c v => by
      change test X Y L (c • v) z = c * test X Y L v z
      refine tendsto_nhds_unique (ht _) (((ht v).const_mul c).congr' (.of_forall fun s => ?_))
      simp [g,partialSum,coeff,Finset.mul_sum,mul_assoc]
  }
  have hb (v : E) : ‖B v‖ ≤ (∑' p, ‖L p‖)*‖v‖ := by
    refine (le_of_tendsto (ht v).norm (.of_forall fun s =>
      partial_dom X Y _ (summable_eval L hL v) s z)).trans ?_
    rw [← tsum_mul_right]
    exact (summable_eval L hL v).tsum_le_tsum (fun p => (L p).le_opNorm v) (hL.mul_right ‖v‖)
  exact ⟨B.mkContinuous _ hb,fun _ => rfl⟩

def signs (A : Type) [Countable A] : System A (Sign.Space A) :=
  ⟨Sign.law A,Sign.sign,Sign.measurable,Sign.abs_sign,Sign.second,Sign.fourth⟩
end Critical.SignMatrix
