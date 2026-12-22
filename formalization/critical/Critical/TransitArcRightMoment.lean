import Critical.MeterTruncation

/-! A right derivative measured on an event of high probability.
The sign and the spatial weight can be included in the secant itself. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology Truncation
set_option maxHeartbeats 440000

open scoped ENNReal

theorem second_of_ae_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℝ} {U : ℕ → Ω → ℝ}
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
 

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Set Ω} {f : ℝ → Ω → ℝ} {d : Ω → ℝ} {M A Y : ℝ}

structure RightMoment (μ : Measure Ω) (E : Set Ω) (f : ℝ → Ω → ℝ) (d : Ω → ℝ) (M : ℝ) : Prop where
  meas : ∀ᶠ u in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f u) μ
  bound : ∀ᶠ u in 𝓝[>] (0:ℝ),
    Integrable (fun z => f u z^2) μ ∧ (∫ z, f u z^2 ∂μ) ≤ M
  convergence : ∀ {θ : ℕ → ℝ}, Tendsto θ atTop (𝓝[>] 0) →
    ∀ᵐ z ∂μ.restrict E, Tendsto (fun n => f (θ n) z) atTop (𝓝 (d z))

theorem RightMoment.square (h : RightMoment μ E f d M) :
    IntegrableOn d E μ ∧ IntegrableOn (fun z => d z^2) E μ ∧ (∫ z in E, d z^2 ∂μ) ≤ M := by
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 0 < 1/((n:ℝ)+1); positivity)⟩
  have hc := h.bound.and h.meas
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.eventually hc)
  let a := fun n => θ (n+n₀)
  let Y := fun n => f (a n)
  have hi (n : ℕ) : Integrable (fun z => Y n z^2) μ := (h₀ _ (Nat.le_add_left n₀ n)).1.1
  have hb (n : ℕ) : (∫ z in E, Y n z^2 ∂μ) ≤ M :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _) (hi n)).trans
      (h₀ _ (Nat.le_add_left n₀ n)).1.2
  have hs : ∀ᵐ z ∂(μ).restrict E, Tendsto (fun n => Y n z) atTop (𝓝 (d z)) :=
    h.convergence (ht.comp (tendsto_add_atTop_nat n₀))
  obtain ⟨hg,hg'⟩ := second_of_ae_limit (fun n => (hi n).integrableOn (s := E)) hs hb
  refine ⟨?_,hg,hg'⟩
  have hm' : AEStronglyMeasurable d ((μ).restrict E) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hs
    exact (h₀ _ (Nat.le_add_left n₀ n)).2.mono_measure Measure.restrict_le_self
  refine (hg.add (integrable_const 1)).mono' hm' (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  change |d z| ≤ d z^2+1
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (d z+1/2)],
    by nlinarith only [sq_nonneg (d z-1/2)]⟩


theorem RightMoment.average (h : RightMoment μ E f d (Real.exp (Y*A)))
    (he : MeasurableSet E) (hr : μ.real Eᶜ ≤ Real.exp (-(Y+2)*A)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |(∫ z, f u z ∂μ) - (∫ z in E, d z ∂μ)| ≤ 4*Real.exp (-A) := by
  let M := Real.exp (Y*A)
  let T := Real.exp ((Y+1)*A)
  let ε := Real.exp (-A)
  let ρ := Real.exp (-(Y+2)*A)
  have ht : 0 < T := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃⟩ := h.square
  have hd : Tendsto (fun u:ℝ × ℝ => |u.2|) (offsets (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [abs_zero] using
        (continuous_snd.abs.tendsto ((0:ℝ),(0:ℝ))).mono_left
          (show offsets (0:ℝ) ≤ 𝓝 ((0:ℝ),(0:ℝ)) from nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_pos.mpr hx
  have h₀ := h.meas
  have hg : Regular μ (fun u:ℝ × ℝ => f |u.2|) 0 E d M ρ := by
    refine ⟨he,hr,h₁,h₂,h₃,hd.eventually h₀,?_⟩
    intro θ hθ
    exact h.convergence (hd.comp hθ)
  have hc : Tendsto (fun t:ℝ => ((0:ℝ),t)) (𝓝[>] 0) (offsets (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds),by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (show 0 < u from hu).ne'⟩
  filter_upwards [h₀,h.bound,
    hc.eventually (hg.compare ht (Real.exp_pos (-A))),self_mem_nhdsWithin] with u hu hx hh hu'
  change |(∫ z, cut T (f |u| z) ∂μ) - (∫ z in E, d z ∂μ)| ≤ ρ*T+ε+M/T at hh
  have hq : M/T = ε := by unfold M T ε;rw [← Real.exp_sub];congr 1;ring
  have hp : ρ*T = ε := by unfold ρ T ε;rw [← Real.exp_add];congr 1;ring
  rw [abs_of_pos (show 0 < u from hu'),hq,hp] at hh
  have hi : Integrable (f u) μ := by
    refine (hx.1.add (integrable_const 1)).mono' hu (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    change |f u z| ≤ f u z^2+1
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (f u z+1/2)],
      by nlinarith only [sq_nonneg (f u z-1/2)]⟩
  have hs := Tangent.Truncation.cost (M:=M) ht (hi.integrableOn (s:=Set.univ))
    hx.1.integrableOn (by rw [setIntegral_univ]; exact hx.2)
  rw [setIntegral_univ,setIntegral_univ,hq,abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans ((add_le_add hs hh).trans_eq (by unfold ε;ring))

end Critical.Tangent
