import PaperAlignment.VaryEndpointControl
import Critical.ProbabilityComplete

/-! Compactness criterion for every surviving band. The early
cutoffs are retained in the compact set as well. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixIntervalsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection





open Set MatrixStart
variable {u}

theorem finite_band (x : VaryEndpoint.Frame) (a b : ℝ) :
    IsCompact ((fun z => lawHomeo.symm (x.law φ W z)) '' Icc a b) := by
  let L := |a|+|b|
  have hL : 0 ≤ L := by unfold L; positivity
  have bound (z : Icc a b) : |z.val| ≤ L := by
    refine abs_le.mpr ⟨?_,?_⟩
    · unfold L
      linarith only [z.property.1,neg_abs_le a, abs_nonneg b]
    · unfold L
      linarith only [z.property.2,le_abs_self b,abs_nonneg a]
  let p := fun z : Icc a b => x.atMass z.val L (bound z)
  have he (z : Icc a b) : (p z).law φ W = x.law φ W z.val := by
    rw [x.mass_law]
    exact (x.atMass 0 L (by simpa using hL)).massLaw_eq (p z) φ W rfl rfl
  have hc : Continuous (fun z : Icc a b => (p z).law φ W) := by
    apply SeqContinuous.continuous
    intro y z hy
    exact Record.Point.law_tendsto (fun n => p (y n)) (p z) φ W (fun _ => rfl)
      ((continuous_subtype_val.tendsto z).comp hy)
      tendsto_const_nhds (fun _ _ => tendsto_const_nhds)
  have ht := isCompact_range (lawHomeo.symm.continuous.comp hc)
  suffices hh : Set.range (lawHomeo.symm ∘ fun z => (p z).law φ W) =
      (fun z => lawHomeo.symm (x.law φ W z)) '' Icc a b from hh ▸ ht
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,congrArg lawHomeo.symm (he z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,congrArg lawHomeo.symm (he ⟨z,hz⟩)⟩

private theorem compact_shadow_bands {X : Type*} [MetricSpace X] [CompleteSpace X]
    (x : ℕ → Set X) (hc : ∀ n, IsCompact (x n))
    (h : ∀ ε > (0:ℝ), ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, ∀ z ∈ x n, ∃ y ∈ K, dist z y < ε) :
    IsCompact (closure (⋃ n, x n)) := by
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε he => ?_
  obtain ⟨K,hK,hs⟩ := h (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hs
  have h₀ : IsCompact (K ∪ ⋃ n : Fin m, x n.val) :=
    hK.union (isCompact_iUnion fun n : Fin m => hc n.val)
  obtain ⟨F,hF,hcov⟩ := Metric.totallyBounded_iff.mp h₀.totallyBounded (ε/2) (by positivity)
  refine ⟨F,hF,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  rcases le_or_gt m n with hn'|hn'
  · obtain ⟨y,hy,hzy⟩ := hm n hn' z hn
    obtain ⟨w,hw,hyw⟩ := mem_iUnion₂.mp (hcov (Or.inl hy))
    exact mem_iUnion₂.mpr ⟨w,hw,Metric.mem_ball.mpr
      (by linarith only [dist_triangle z y w,hzy,Metric.mem_ball.mp hyw])⟩
  · obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp
      (hcov (Or.inr (mem_iUnion.mpr ⟨⟨n,hn'⟩,hn⟩)))
    exact mem_iUnion₂.mpr ⟨w,hw,Metric.mem_ball.mpr
      (lt_trans (Metric.mem_ball.mp hzw) (half_lt_self he))⟩

variable {φ W}
theorem compact_dyadic {x : ℕ → VaryEndpoint.Frame}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (I : ℕ → Shooting.Interval) (k : ℕ) {D : ℝ} (ha : 0 < α)
    (h : ∀ᶠ n in atTop, ∀ z ∈ Shooting.points (I n), NearDyadic φ W k D α (x n) z) :
    IsCompact (closure (⋃ n, (x n).law φ W '' Shooting.points (I n))) := by
  letI := levyProkhorov_complete Fourier
  let K := fun n => (fun z => lawHomeo.symm ((x n).law φ W z)) '' Shooting.points (I n)
  have hK : IsCompact (closure (⋃ n, K n)) := by
    apply compact_shadow_bands _ (fun n => finite_band φ W (x n) (I n).1 (I n).2)
    intro ε hε
    have hh := (scale_exp_tendsto ha).const_mul D
    rw [mul_zero] at hh
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop k).and (hh.eventually (gt_mem_nhds hε))).exists
    refine ⟨_,coarse_compact φ W j,?_⟩
    filter_upwards [h,(MatrixStart.last hw).eventually (eventually_gt_atTop j)] with n hn hlast
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw',hd⟩ := hn z hz j hj hlast
    exact ⟨w,hw',hd.trans_lt hj'⟩
  apply (hK.image lawHomeo.continuous).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hK.image lawHomeo.continuous).isClosed
  intro μ hμ
  obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp hμ
  exact ⟨_,subset_closure (mem_iUnion.mpr ⟨n,z,hz,rfl⟩),lawHomeo.apply_symm_apply _⟩

end Critical.Trajectory.Chart
