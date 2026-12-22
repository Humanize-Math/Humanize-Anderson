import PaperAlignment.VaryLayerKernel

/-! Spectral bands for a single sequence of laws. The terminal estimate
belongs to the original law, while an individual coarse law is used
for each earlier band. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes Bands
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u t m : ℝ} {ν : Law} {x : ℕ → Frame} {c : ℕ → ℝ}

structure LayerBounds (μ : ℕ → Law) (t : ℝ) (last : ℕ → ℕ) where
  α : ℝ
  ξ : ℝ
  a : ℝ
  rate : ℝ
  C : ℝ
  alpha_pos : 0 < α
  xi_pos : 0 < ξ
  rate_pos : 0 < a
  constant : 2 ≤ C
  margin : 4*ξ < 2*t*α
  cost : 32*α + a ≤ rate
  terminal : ∀ᶠ n in atTop, (μ n : Measure Fourier).real
    {y | ¬HS C ξ (scale (last n)) y} ≤ C*Real.exp (-a*scale (last n))
  comparison : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ k ∈ Finset.Ico j (last n),
    ∃ ρ : Law, dist (lawHomeo.symm (μ n)) (lawHomeo.symm ρ) ≤ C*Real.exp (-rate*scale k) ∧
      (ρ : Measure Fourier).real {y | ¬HS C ξ (scale k) y} ≤ C*Real.exp (-a*scale k)

variable {μ : ℕ → Law} {last : ℕ → ℕ}

theorem order_compatible {y : Fourier} (hy : HasOrder t y) :
    Compatible t (orderSample t y) y := by
  intro k
  rw [orderSample_apply hy,raw,← mul_div_assoc,div_eq_iff
    (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne'),mul_right_comm,
    ← Complex.ofReal_mul,← factor_add,sub_add_cancel]

theorem LayerBounds.tail (b : LayerBounds μ t last)
    (ht : 0 < t) (hd : Tendsto last atTop atTop)
    (ho : ∀ n, ∀ᵐ y ∂(μ n : Measure Fourier), HasOrder t y) :
    ∀ δ : ℝ, 0 < δ → ∃ j : ℕ, ∀ᶠ n in atTop,
      levyProkhorovDist (orderLaw t (μ n) : Measure Fourier)
        ((μ n : Measure Fourier).map (project (b.α*scale j) ht.le)) ≤ δ := by
  have hc := b.constant
  have hbad := band_bad_bound lawHomeo ScaledLP.BL b.rate_pos b.alpha_pos b.xi_pos b.cost
    (by linarith only [hc] : 0 ≤ b.C)
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp hbad
  let V := fun n => endpoint b.C t b.α b.ξ (scale (last n))
  have hv : Tendsto V atTop (𝓝 0) :=
    (endpoint_limit b.C ht b.alpha_pos (by linarith only [b.margin,b.xi_pos])).comp hd
  let D := fun n => {y : Fourier | ¬HS b.C b.ξ (scale (last n)) y} ∪ {y | ¬HasOrder t y}
  have hr : Tendsto (fun n => (μ n : Measure Fourier).real (D n)) atTop (𝓝 0) := by
    have hu := ((scale_exp_tendsto b.rate_pos).comp hd).const_mul b.C
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [b.terminal] with n hn
    refine (measureReal_union_le _ _).trans ?_
    rw [Measure.real,Measure.real,ae_iff.mp (ho n),ENNReal.toReal_zero,add_zero]
    exact hn
  have hh := ((scale_tendsto.comp hd).const_mul_atTop b.alpha_pos).eventually
    (eventually_ge_atTop (1:ℝ))
  refine projection_tail_of_bands (fun n => (μ n : Measure Fourier))
    (fun _ => orderSample t) (fun j _ => project (b.α*scale j) ht.le)
    (fun _ => orderSample_measurable t) (fun _ _ => (project_cont _ _).measurable)
    (fun j n => Finset.Ico j (last n)) (fun _ k => {y | bad b.α b.ξ k y}) D V hv hr
    b.rate_pos (sub_pos.mpr b.margin) (show 0 ≤ 2*b.C by linarith only [hc]) ?_
  filter_upwards [b.comparison,eventually_ge_atTop k₀] with j hj hj₀
  filter_upwards [hj,hh,hd.eventually (eventually_ge_atTop j)] with n hn hn' hlast
  refine ⟨fun _ h => (Finset.mem_Ico.mp h).1,?_,?_⟩
  · intro k hk
    obtain ⟨ρ,hρ,hh⟩ := hn k hk
    exact h₀ k (hj₀.trans (Finset.mem_Ico.mp hk).1) _ ρ hρ hh
  intro y hy hgood
  have hterm : HS b.C b.ξ (scale (last n)) y :=
    Classical.byContradiction fun he => hy (Or.inl he)
  have hc' : HasOrder t y := Classical.byContradiction fun he => hy (Or.inr he)
  have hx := order_compatible hc'
  exact (finite_tail ht.le _ _ (by linarith only [hc] : 4 ≤ 2*b.C)
    (sub_pos.mpr b.margin) hx hlast hgood).trans
      (add_le_add (endpoint_bound ht.le _ _ ht hn' hx hterm) le_rfl)

end Critical.VaryEndpoint
