import PaperAlignment.VaryEndpointMeterExtract

/-! Compactness at all positive levels simultaneously in the physical mass.
There is no bound on the displacement relative to the reference center. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.Chart Set
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance meterCompactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

private theorem close_meter_set {X : Type*} [MetricSpace X] {K : Set X}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ K) →
      ∃ (σ : ℕ → ℕ) (y : X), StrictMono σ ∧ Tendsto (x ∘ σ) atTop (𝓝 y)) :
    IsCompact (closure K) := by
  apply UniformSpace.isCompact_iff_isSeqCompact.mpr
  intro x hx
  choose z hz hd using fun n =>
    Metric.mem_closure_iff.mp (hx n) (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨σ,y,hs,hy⟩ := h z hz
  have hdist : Tendsto (fun n => dist (z n) (x n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (x ∘ σ) atTop (𝓝 y) := hy.congr_dist (hdist.comp hs.tendsto_atTop)
  exact ⟨y,isClosed_closure.mem_of_tendsto ht (.of_forall fun n => hx (σ n)),σ,hs,ht⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {x : ℕ → Frame} {u δ : ℝ}

private theorem finite_meter_band (f : Frame) (hd : 0 < δ) :
    ∃ B : Set Laws, IsCompact B ∧
      ∀ c : ℝ, δ ≤ score (f.law φ W c) → lawHomeo.symm (f.law φ W c) ∈ B := by
  have h : {c | score (f.law φ W c) < δ} ∈ cocompact ℝ :=
    (f.profile φ W).2.2.eventually (gt_mem_nhds hd)
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp h
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  have hb : IsCompact ((fun z => lawHomeo.symm (f.law φ W z)) '' Icc (-R) R) := by
    rw [Frame.law_eq_of_whiteNoiseLaw φ W V f]
    exact finite_band φ V f (-R) R
  refine ⟨_,hb,fun c hc => ⟨c,?_,rfl⟩⟩
  have hm : c ∈ K := by
    by_contra hn
    exact (not_lt.mpr hc) (hs hn)
  exact abs_le.mp (show |c| ≤ R from hR c hm)

/-- Every mass above a fixed positive score belongs to a relatively compact
family, including all early cutoffs. The white noise need not be canonical. -/
theorem compact_superlevel
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) (hd : 0 < δ) :
    IsCompact (closure (⋃ n, (x n).law φ W '' {c | δ ≤ score ((x n).law φ W c)})) := by
  let K := fun n => (fun c => lawHomeo.symm ((x n).law φ W c)) ''
    {c | δ ≤ score ((x n).law φ W c)}
  have hK : IsCompact (closure (⋃ n, K n)) := by
    apply close_meter_set
    intro z hz
    choose ρ hρ using fun n => mem_iUnion.mp (hz n)
    choose c hc he using hρ
    by_cases h : Tendsto ρ atTop atTop
    · have hsub : Window atTop u (fun n => (x (ρ n)).i) (fun n => (x (ρ n)).G) :=
        ⟨hw.cutoff.comp h,h.eventually hw.symmetric,
          ⟨_,h.eventually hw.size.choose_spec⟩,hw.reciprocal.comp h⟩
      have hno : ¬Tendsto (fun n => score ((x (ρ n)).law φ W (c n))) atTop (𝓝 0) := by
        intro ht
        obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
        exact (not_lt.mpr (hc n)) hn
      obtain ⟨σ,ν,hσ,hν,_⟩ := cluster_of_not_escape (x:=x ∘ ρ) (c:=c) hsub hno
      refine ⟨σ,lawHomeo.symm ν,hσ,?_⟩
      have hy : Tendsto (fun n => lawHomeo.symm ((x (ρ (σ n))).law φ W (c (σ n))))
          atTop (𝓝 (lawHomeo.symm ν)) := (lawHomeo.symm.continuous.tendsto ν).comp hν
      exact hy.congr (fun n => he (σ n))
    · rw [tendsto_atTop] at h
      obtain ⟨j,hj⟩ := not_forall.mp h
      obtain ⟨τ,hτ,ht⟩ := extraction_of_frequently_atTop (not_eventually.mp hj)
      choose B hB hm using fun n => finite_meter_band φ W (x n) hd
      have hi := isCompact_iUnion fun i : Fin j => hB i.val
      have hv (n : ℕ) : (z ∘ τ) n ∈ ⋃ i : Fin j, B i.val := by
        refine mem_iUnion.mpr ⟨⟨ρ (τ n),lt_of_not_ge (ht n)⟩,?_⟩
        rw [Function.comp_apply,← he (τ n)]
        exact hm _ _ (hc _)
      obtain ⟨v,_,σ,hσ,hv'⟩ := hi.tendsto_subseq hv
      exact ⟨τ ∘ σ,v,hτ.comp hσ,hv'⟩
  apply (hK.image lawHomeo.continuous).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.image lawHomeo.continuous).isClosed
  intro μ hμ
  obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp hμ
  exact ⟨_,subset_closure (mem_iUnion.mpr ⟨n,z,hz,rfl⟩),lawHomeo.apply_symm_apply _⟩

end Critical.VaryEndpoint
