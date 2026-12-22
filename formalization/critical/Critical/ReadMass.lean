import Critical.Assembly

/-! Section 14, final formula. The individual readouts may diverge.
Only their difference on the two centered laws has a prescribed limit. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    {e : X ≃ₜ Law} {S : Scheme Cutoff K X} {c : ℝ}

def MassObservable.value (A : MassObservable e S c) (j : ℕ) (μ : Law) :=
  ∫ z, A.J j z ∂(μ : Measure Fourier)

theorem MassObservable.value_lim (A : MassObservable e S c)
    (hc : 0 < c) (he : BLControl e) (ha : S.Approximation)
    {C : ℝ} (_hC : 0 ≤ C) (herr : ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-c * scale j))
    {p : ℕ → K} {μ : X} (hp : S.Represents p μ) :
    Tendsto (fun j => A.value j (e μ) - S.mass j (p j)) atTop (𝓝 0) := by
  obtain ⟨b,H,hb,_,hread⟩ := A.accuracy
  obtain ⟨⟨i,a,m,hi,hm,hl⟩,hrep⟩ := hp
  have hc' (j) : Continuous (A.value j) := by
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup _ (A.continuous j)
        (Real.exp (c * scale j / 2)) (fun z => by rw [Real.norm_eq_abs]; exact A.bound j z))
  have hz : Tendsto (fun j => C * Real.exp (-(c/2)*scale j) + H * Real.exp (-b*scale j))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((scale_exp_tendsto (show 0 < c/2 by positivity)).const_mul C).add
      ((scale_exp_tendsto hb).const_mul H)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hrep, herr, hread i a m hi hm, hz.eventually (gt_mem_nhds hε)]
    with j hj h₁ h₂ h₃
  have ht := tendsto_pi_nhds.mp hl j
  have hv := (((hc' j).comp e.continuous).comp (ha.coarse_cont j)).continuousAt.tendsto.comp ht
  have hw := (ha.mass_cont j).continuousAt.tendsto.comp ht
  have hco : |A.value j (e (S.coarse j (p j))) - S.mass j (p j)| ≤ H * Real.exp (-b*scale j) :=
    le_of_tendsto (hv.sub hw).abs h₂
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ((abs_sub_le _ (A.value j (e (S.coarse j (p j)))) _).trans
    (add_le_add ?_ hco)) h₃
  have hsize : 1 ≤ Real.exp (c * scale j / 2) :=
    Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity)
  refine (he.scaled _ _ hsize (A.continuous j) (A.bound j) (A.lip j)).trans
    ((mul_le_mul_of_nonneg_left (hj.trans h₁) (Real.exp_pos _).le).trans_eq ?_)
  rw [show -(c/2)*scale j = c*scale j/2 + -c*scale j by ring, Real.exp_add]
  ring

theorem MassObservable.difference (A : MassObservable e S c)
    (hc : 0 < c) (he : BLControl e) (ha : S.Approximation)
    {C : ℝ} (hC : 0 ≤ C) (herr : ∀ᶠ j in atTop, S.error j ≤ C * Real.exp (-c * scale j))
    {i : ℕ → Cutoff} {p : ℕ → K} {ν : ℝ → X} (hf : S.Family i p ν)
    (b m₁ m₂ : ℝ) :
    Tendsto (fun j => A.value j (e (ν (m₂+b))) - A.value j (e (ν (m₁+b))))
      atTop (𝓝 (m₂-m₁)) := by
  obtain ⟨q,hq,h₁⟩ := hf.realizes (m₁+b)
  obtain ⟨r,hr,h₂⟩ := hf.realizes (m₂+b)
  have hl := ((A.value_lim hc he ha hC herr hr).sub
    (A.value_lim hc he ha hC herr hq)).add (S.delta_sub h₁ h₂)
  rw [sub_self,zero_add,add_sub_add_right_eq_sub] at hl
  convert hl using 1
  funext j
  unfold Scheme.delta
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

theorem mass_difference [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (h : LocalEstimates φ W e S u Q) {ν : ℝ → Law} (hw : WindowLimit φ W u ν)
    (m₁ m₂ : ℝ) : Tendsto (fun j =>
      h.observable.value j (ν m₂) - h.observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) := by
  have hphys := physical_estimates φ W e S h
  have ha := hphys.finite.approximation
  have hd := PhysicalEstimates.detection φ W e S hphys
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence u
  rw [← h.cutoff] at hi
  obtain ⟨σ,p,ρ,_,hf⟩ := S.subfamily ha (S.rigidity ha hphys.finite.comparison) hi
  let b := center ((score ∘ e) ∘ ρ)
  have eq (m : ℝ) : ν m = e (ρ (m+b)) := by
    let j := i ∘ σ
    let z := fun n => (j n, referenceMass φ W (j n) + (j n).width * m)
    have hz : Tendsto z atTop (window φ W u (𝓝 m)) := by
      refine (window_spec φ W).mpr ⟨h.cutoff ▸ hf.terminal,?_⟩
      have heq (n) : displacement φ W (z n).1 (z n).2 = m := by
        change displacement φ W (j n) (referenceMass φ W (j n) + (j n).width * m) = m
        rw [displacement, ← Cutoff.normalized, add_sub_cancel_left,
          mul_div_cancel_left₀ _ (j n).width_pos.ne']
      simp_rw [heq]
      exact tendsto_const_nhds
    have hc' := S.centered_limit _ hd hf (m := m) (c := fun n => (z n).2)
      (by simp_rw [location_exact φ W e S hphys]; exact ((window_spec φ W).mp hz).2)
    apply tendsto_nhds_unique ((hw.weak m).comp hz)
    simpa only [Function.comp_def,h.law,actual,Scheme.recenter,b,j,z] using
      (e.continuous.tendsto _).comp hc'
  obtain ⟨C,hC,herr⟩ := h.error
  rw [eq m₁,eq m₂]
  exact h.observable.difference h.positive h.metric ha hC herr hf b m₁ m₂
end Critical
