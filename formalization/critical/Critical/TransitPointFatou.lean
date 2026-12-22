import Critical.PivotLimit

/-! Quantitative Fatou estimate on the safe part of the actual product law. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 320000

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {μ : Measure Ω} {x : E} {f : E → Ω → F} {D : E → Ω → F}

open scoped ENNReal

private theorem bound_to_limit {M : ℝ} {μ : Measure Ω} {U : ℕ → Ω → ℝ}
    {V : Ω → ℝ} (hi : ∀ n, Integrable (fun z => U n z ^ 2) μ)
    (hs : ∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (V z)))
    (hb : ∀ n, (∫ z, U n z ^ 2 ∂μ) ≤ M) :
    Integrable (fun z => V z ^ 2) μ ∧ (∫ z, V z ^ 2 ∂μ) ≤ M := by
  have hd : 0 ≤ M := (integral_nonneg (fun _ => sq_nonneg _)).trans (hb 0)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => U n z^2) atTop (𝓝 (V z^2)) :=
    hs.mono fun _ hz => hz.pow 2
  have hm : AEStronglyMeasurable (fun z => V z^2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hu : (∫⁻ z, ENNReal.ofReal (V z^2) ∂μ) ≤ ENNReal.ofReal M := by
    have he : (fun z => ENNReal.ofReal (V z^2)) =ᵐ[μ]
        (fun z => liminf (fun n => ENNReal.ofReal (U n z^2)) atTop) :=
      ht.mono fun _ hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hz : Integrable (fun z => V z^2) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu
theorem StrictLimits.second_bound {C : ℝ} {S : Set Ω} (h : StrictLimits (μ.restrict S) f x D)
    (hs : ∀ᶠ u in 𝓝 x, Integrable (fun z => ‖f u z - f x z‖^2) μ ∧
      (∫ z, ‖f u z - f x z‖^2 ∂μ) ≤ C*dist u x ^ 2) (v : E) :
    (∫ z in S, ‖D v z‖^2 ∂μ) ≤ C*‖v‖^2 := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  let p n := (x,t n)
  have hn (n) : t n ≠ 0 := by unfold t; positivity
  have hp : Tendsto p atTop (offsets x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall hn⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (((offsets_move v).comp hp).eventually hs)
  let U (i : ℕ) (z : Ω) := ‖(t i)⁻¹ • (f (x+t i • v) z - f x z)‖
  have hi (i) (hi : K ≤ i) : Integrable (fun z => U i z^2) μ ∧
      (∫ z, U i z^2 ∂μ) ≤ C*‖v‖^2 := by
    obtain ⟨h₁,h₂⟩ := hK i hi
    simp only [U,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    refine ⟨h₁.const_mul _,?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq ?_
    change (t i)⁻¹^2*(C*dist (x+t i • v) x^2) = _
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    field_simp [hn i]
    ring
  refine (bound_to_limit (U := fun i => U (i+K)) (M := C*‖v‖^2)
    (fun i => (hi _ (Nat.le_add_left K i)).1.integrableOn) ?_ (fun i => ?_)).2
  · exact (h v p hp).mono fun _ hz => (hz.comp (tendsto_add_atTop_nat K)).norm
  exact (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
      (hi _ (Nat.le_add_left K i)).1).trans (hi _ (Nat.le_add_left K i)).2

end Critical.Tangent
