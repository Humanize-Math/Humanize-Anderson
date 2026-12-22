import Critical.OriginTouchIndependent

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : ℕ → UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem regional_three (he : ∀ n, 0 < ε n) (x y z : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, ε n*(φ n).radius ≤ D) (hd : 2*(R+D) < dist x y) (hd' : 2*(R+D) < dist x z) :
    IndepFun (fun ω n => (φ n).regionalSample W (ε n) (testing R x) ω)
      (fun ω => ((fun n => (φ n).regionalSample W (ε n) (testing R y) ω),
        fun n => (φ n).regionalSample W (ε n) (testing R z) ω)) (P : Measure Ω) := by
  let E (z) := Metric.closedBall (z : UnitTorus) R
  letI (z : UnitTorus) : Nonempty (E z) := ⟨⟨z,Metric.mem_closedBall_self hr⟩⟩
  letI (z : UnitTorus) : CompactSpace (E z) :=
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let d (z) := TopologicalSpace.denseSeq (E z)
  let f (z) (i : ℕ × ℕ) := (φ i.1).test (he i.1) (d z i.2).1
  let X (z) (ω) (i) := W.evaluate (f z i) ω
  let Y (z) (ω) (n) := (φ n).regionalSample W (ε n) (E z) ω
  have hdis : Disjoint (Metric.closedBall x (R+D))
      (Metric.closedBall y (R+D) ∪ Metric.closedBall z (R+D)) := by
    refine Set.disjoint_left.mpr fun w hx h => ?_
    rcases h with hy|hz
    · linarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,dist_triangle x w y,
        dist_comm x w,hd]
    linarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hz,dist_triangle x w z,
      dist_comm x w,hd']
  have hs (z) (i : ℕ × ℕ) : ∀ᵐ p ∂(volume : Measure UnitTorus),
      p ∉ Metric.closedBall z (R+D) → f z i p = 0 := by
    filter_upwards [(φ i.1).test_zero_outside_enlargedBall (he i.1) z R (d z i.2).2] with p hp
    exact fun h => hp (fun h₀ => h (Metric.closedBall_subset_closedBall
      (add_le_add le_rfl (hu _)) h₀))
  let g : (ℕ × ℕ) ⊕ (ℕ × ℕ) → RealTorusL2 := Sum.elim (f y) (f z)
  have hg (i) : ∀ᵐ p ∂(volume : Measure UnitTorus),
      p ∉ Metric.closedBall y (R+D) ∪ Metric.closedBall z (R+D) → g i p = 0 := by
    rcases i with i|i
    · filter_upwards [hs y i] with p hp
      exact fun he => hp (fun hn => he (Or.inl hn))
    · filter_upwards [hs z i] with p hp
      exact fun he => hp (fun hn => he (Or.inr hn))
  have hi := whiteNoise_disjoint_region_data W (f x) g hdis (hs x) hg
  have recovers (z) : ∃ T : (ℕ × ℕ → ℝ) → (ℕ → RegionalNoiseSample (E z)),
      Measurable T ∧ T ∘ X z =ᵐ[(P : Measure Ω)] Y z := by
    choose t hm ht using fun n => (φ n).exists_regionalSample_from_dense_probes W (he n) (E z)
    refine ⟨fun u n => t n (fun k => u (n,k)),
      measurable_pi_lambda _ (fun n => (hm n).comp
        (measurable_pi_lambda _ (fun k => measurable_pi_apply (n,k)))),?_⟩
    filter_upwards [ae_all_iff.mpr ht] with ω hω
    exact funext hω
  obtain ⟨F,hF,hx⟩ := recovers x
  obtain ⟨G,hG,hy⟩ := recovers y
  obtain ⟨H,hH,hz⟩ := recovers z
  let L (u : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ) :=
    (G (fun i => u (.inl i)), H (fun i => u (.inr i)))
  have hL : Measurable L :=
    (hG.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inl i : (ℕ × ℕ) ⊕ (ℕ × ℕ)))).prodMk
      (hH.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (Sum.inr i : (ℕ × ℕ) ⊕ (ℕ × ℕ))))
  refine (hi.comp hF hL).congr hx ?_
  filter_upwards [hy,hz] with ω hy hz
  exact Prod.ext hy hz

end Critical.Shield.Method.Paths
