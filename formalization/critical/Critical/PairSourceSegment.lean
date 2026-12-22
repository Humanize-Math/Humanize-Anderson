import Critical.PairSourceChange

/-! A single smooth interval, observed at a fixed later smoothing time.
The accumulated exponential weights telescope across all intervals. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceSegmentProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 226000



variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator} {a b t y B C : ℝ} {n : ℕ}

open Segment

private theorem fix_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℝ → X → ℂ) (p : Y → X) (h : Continuous (fun z : ℝ × X => k z.1 z.2)) (hp : Continuous p) :
    Continuous (uncurry fun s => k s ∘ p) :=
  h.comp (continuous_fst.prodMk (hp.comp continuous_snd))

private theorem val_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : X → ℂ) (p : Y → X) (h : Continuous k) (hp : Continuous p) :
    Continuous (k ∘ p) := h.comp hp

theorem unprojected {l : ℕ} (h : Segment V D a b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : t ∈ Icc a b) (y : ℝ) (e : Fin n × Bool ≃ Fin (l+1)) (p : ℤ) :
    let N (E : (Fin l → UnitTorus) → ℂ) :=
      scaledCumulantNorm p (Real.exp y) E
    let F (s : ℝ) := tensor μ (V s) y ∘ Segment.site e
    let G (s : ℝ) := generator μ (V s) (D s) y ∘ Segment.site e
    IntegrableOn (fun s => N (G s)) (Ioc a t) ∧
      N (F t) ≤ N (F a) + ∫ s in Ioc a t, N (G s) := by
  intro N F G
  let ν : Measure ℝ := volume.restrict (Ioc a t)
  let T := Fin l → UnitTorus
  have hc : Continuous (uncurry G) :=
    fix_cont (fun s => generator μ (V s) (D s) y) (Segment.site e)
      (h.cont (n := n) μ y) (Segment.site_cont e)
  have hg : Integrable (uncurry G) (ν.prod volume) := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      ((isCompact_Icc (a := a) (b := t)).prod isCompact_univ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (le_refl _))
  have hf : Continuous (F a) := val_cont (tensor μ (V a) y) (Segment.site e)
    ((h.value.limit a n).cont μ (peeling y)) (Segment.site_cont e)
  have hi : Integrable (F a) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : T) : F t z = F a z + ∫ s, G s z ∂ν := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (h.evolve μ ht.1 ht.2 y (Segment.site e z))
  exact ⟨integrable_scaledCumulantNorm_param ν (Real.exp_pos y) p G hg,
    scaledCumulantNorm_add_integral_le ν (Real.exp_pos y) p _ _ G hi hg he⟩

theorem duhamel (h : Segment V D a b) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : t ∈ Icc a b) (y : ℝ) (e : Order n) :
    let N := @observe n y
    let F (s : ℝ) := curve μ (V s) e y
    let G (s : ℝ) := relativeSource μ (V s) (D s) y e
    IntegrableOn (fun s => N (G s)) (Ioc a t) ∧
      N (F t) ≤ N (F a) + ∫ s in Ioc a t, N (G s) := by
  intro N F G
  let p := 4-2*(n:ℤ)
  by_cases hn : n = 2
  · simp only [N,observe,if_pos hn]
    exact h.projected μ ht y e p
  simp only [N,observe,if_neg hn]
  exact unprojected h μ ht y e p

theorem decay_integral (ht : a ≤ t) (y q : ℝ) :
    (∫ s in Ioc a t, q*Real.exp (-(y-s))) =
      q*(Real.exp (-(y-t))-Real.exp (-(y-a))) := by
  have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (-(y-s))) (Real.exp (-(y-s))) s := by
    simpa using (((hasDerivAt_id' s).const_sub y).neg.exp)
  rw [integral_const_mul,← intervalIntegral.integral_of_le ht]
  have hc : Continuous (fun s => Real.exp (-(y-s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]

theorem DecayRate.motion (h : DecayRate n C) (hC : 0 ≤ C) (hv : Segment V D a b)
    (ht : t ∈ Icc a b) (hy : t ≤ y) (e : Order n)
    (he : ∀ s ∈ Icc a t, Exact (fun u => relativeSource μ (V s) (D s) u e) s)
    (hs : ∀ s ∈ Icc a t, rawCost (n := n) s (relativeSource μ (V s) (D s) s e) ≤ B) :
    observe (n := n) y (curve μ (V t) e y) ≤ observe (n := n) y (curve μ (V a) e y) +
      (C*B)*(Real.exp (-(y-t))-Real.exp (-(y-a))) := by
  obtain ⟨hi,hb⟩ := duhamel hv μ ht y e
  rw [← decay_integral ht.1]
  have hc : Continuous (fun s => (C*B)*Real.exp (-(y-s))) := by fun_prop
  refine hb.trans (add_le_add (le_refl _) (setIntegral_mono_on hi
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc ?_))
  intro s hu
  have hu' := Ioc_subset_Icc_self hu
  exact (h (hu.2.trans hy) (he s hu')).trans ((mul_le_mul_of_nonneg_left (hs s hu')
    (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring))

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
