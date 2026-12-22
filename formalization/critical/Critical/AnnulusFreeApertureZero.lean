import Critical.AnnulusFreeBeams

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology
set_option maxHeartbeats 480000

variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Ω → E →L[ℝ] ℝ}

private theorem aperture_simple
    (h : ∀ (u : E) (s : Set Ω), MeasurableSet[m] s →
      Integrable (s.indicator (fun z => T z u)) μ ∧
        ∫ z, s.indicator (fun z => T z u) z ∂μ = 0)
    (Y : @SimpleFunc Ω m E) :
    Integrable (fun z => T z (Y z)) μ ∧ ∫ z, T z (Y z) ∂μ = 0 := by
  apply @SimpleFunc.induction _ _ m _ (fun F =>
    Integrable (fun z => T z (F z)) μ ∧ ∫ z, T z (F z) ∂μ = 0)
    (fun u s hs => ?_) (fun F G _ hf hg => ?_) Y
  · have he : (fun z => T z (s.indicator (Function.const Ω u) z)) =
        s.indicator (fun z => T z u) := by
      funext z
      by_cases hz : z ∈ s <;> simp [hz]
    simp only [SimpleFunc.const_zero,SimpleFunc.coe_piecewise,SimpleFunc.coe_const,
      SimpleFunc.coe_zero,Set.piecewise_eq_indicator,he]
    exact h u s hs
  · simp only [@SimpleFunc.coe_add _ _ m _ F G,Pi.add_apply,map_add]
    refine ⟨hf.1.add hg.1,?_⟩
    rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]

private theorem aperture_limits {Z D : Type*} [mZ : MeasurableSpace Z]
    [NormedAddCommGroup D] [SecondCountableTopology D] {Y : Z → D}
    (hm : StronglyMeasurable Y) :
    ∃ Y' : ℕ → @SimpleFunc Z mZ D, (∀ z, Tendsto (fun n => Y' n z) atTop (𝓝 (Y z))) ∧
        ∀ z n, ‖Y' n z‖ ≤ ‖Y z‖+‖Y z‖ := by
  letI : MeasurableSpace D := borel _
  letI : BorelSpace D := ⟨rfl⟩
  let y₀ := (show (0:D) ∈ (Set.univ : Set D) from mem_univ _)
  exact ⟨SimpleFunc.approxOn Y hm.measurable Set.univ 0 y₀,
    fun z => SimpleFunc.tendsto_approxOn hm.measurable y₀ (x:=z) (subset_closure (mem_univ _)),
    SimpleFunc.norm_approxOn_zero_le hm.measurable y₀⟩

/-- A centered linear functional still pairs to zero against integrable local
directions. The conditioning sigma-algebra may include null sets. -/
theorem aperture_orthogonal [SecondCountableTopology E]
    (h : ∀ (u : E) (s : Set Ω), MeasurableSet[m] s →
      Integrable (s.indicator (fun z => T z u)) μ ∧
        ∫ z, s.indicator (fun z => T z u) z ∂μ = 0)
    {C : ℝ} (hb : ∀ᵐ z ∂μ, ‖T z‖ ≤ C) {Y : Ω → E}
    (hm : StronglyMeasurable[m] Y) (hi : Integrable Y μ) :
    ∫ z, T z (Y z) ∂μ = 0 := by
  obtain ⟨Y',hY,hY'⟩ := aperture_limits (mZ:=m) hm
  let F (k : ℕ) (z : Ω) := T z (Y' k z)
  have he (k : ℕ) : Integrable (F k) μ ∧ (∫ z, F k z ∂μ) = 0 :=
    aperture_simple h (Y' k)
  have hlim : Tendsto (fun k => ∫ z, F k z ∂μ) atTop (𝓝 (∫ z, T z (Y z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |C| * (‖Y z‖+‖Y z‖)) (fun k => (he k).1.aestronglyMeasurable)
        ((hi.norm.add hi.norm).const_mul _) ?_ ?_
    · intro k
      filter_upwards [hb] with z hz
      exact ((T z).le_opNorm _).trans (mul_le_mul (hz.trans (le_abs_self _))
        (hY' z k)
        (norm_nonneg _) (abs_nonneg _))
    exact .of_forall fun z => ((T z).continuous.tendsto _).comp (hY z)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun k => (he k).2.symm))

end Critical.Tangent.FreeSum
