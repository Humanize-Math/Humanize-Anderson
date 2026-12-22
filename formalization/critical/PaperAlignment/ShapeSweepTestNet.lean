import PaperAlignment.ShapeSweep

/-! A finite expectation net. First approximate the compact image of the
actual law. Only the expectations at this finite list of laws have to
be discretized, so the representative tests are independent of any
subdivision or auxiliary motion. -/
noncomputable section
namespace Critical.Shape.Sweep
open PAM4D FixedMass MeasureTheory Filter Topology Set RealAxis
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {X : Type*} [MetricSpace X] {K : Set X} {ρ : X → Law}
    {N C r δ e : ℝ}

abbrev BLFunction := {f : Fourier → ℝ // Paper.BL.Test f}

def value (f : BLFunction) (μ : Law) := ∫ z, f.val z ∂(μ : Measure Fourier)

theorem value_bound (f : BLFunction) (μ : Law) : |value f μ| ≤ 1 := by
  rw [value,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans_eq ?_
  · exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact f.property.1 z
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem value_cost (f : BLFunction) (μ ν : Law) :
    |value f μ - value f ν| ≤ dist (lawHomeo.symm μ) (lawHomeo.symm ν) :=
  (Paper.BL.test_le μ ν f.property).trans (Paper.BL.le_lp _ _)

theorem test_net (hK : IsCompact K) (hρ : ContinuousOn ρ K) (hδ : 0 < δ) :
    ∃ (I : Type) (_ : Finite I) (g : I → BLFunction), ∀ f : BLFunction, ∃ i : I, ∀ x ∈ K,
      |value f (ρ x) - value (g i) (ρ x)| ≤ δ := by
  classical
  have hc : IsCompact ((lawHomeo.symm ∘ ρ) '' K) :=
    hK.image_of_continuousOn (lawHomeo.symm.continuous.comp_continuousOn hρ)
  have he : 0 < δ/3 := by positivity
  obtain ⟨S,_,hS,hs⟩ := Metric.finite_approx_of_totallyBounded hc.totallyBounded _ he
  letI := hS.fintype
  let Y : BLFunction → S → ℝ := fun f μ => value f (lawHomeo μ.val)
  have hy : Set.range Y ⊆ Metric.closedBall (0 : S → ℝ) 1 := by
    rintro _ ⟨f,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro μ
    rw [Real.norm_eq_abs]
    exact value_bound _ _
  have ht := (isCompact_closedBall (0 : S → ℝ) 1).totallyBounded.subset hy
  obtain ⟨T,hT,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded ht _ he
  let g : T → BLFunction := fun i => (hT i.property).choose
  refine ⟨T,hfin.to_subtype,g,?_⟩
  intro f
  obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self f))
  let i : T := ⟨a,ha⟩
  have hi : dist (Y f) (Y (g i)) ≤ δ/3 := by
    rw [show Y (g i) = a from (hT i.property).choose_spec]
    exact (Metric.mem_ball.mp ha').le
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_image_of_mem _ hx))
  have hd : dist (lawHomeo.symm (ρ x)) (lawHomeo.symm (lawHomeo b)) ≤ δ/3 := by
    rw [lawHomeo.symm_apply_apply]
    exact (Metric.mem_ball.mp hb').le
  have hmid := (dist_le_pi_dist _ _ (⟨b,hb⟩ : S)).trans hi
  rw [Real.dist_eq] at hmid
  have hu := (value_cost f _ _).trans hd
  have hv := (value_cost (g i) _ _).trans hd
  change |value f (lawHomeo b) - value (g i) (lawHomeo b)| ≤ _ at hmid
  rw [abs_sub_comm] at hv
  refine (abs_sub_le _ (value f (lawHomeo b)) _).trans ?_
  refine (add_le_add hu ((abs_sub_le _ (value (g i) (lawHomeo b)) _).trans
    (add_le_add hmid hv))).trans ?_
  linarith

end Critical.Shape.Sweep
