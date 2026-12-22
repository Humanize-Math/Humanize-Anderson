import Critical.ShortCubicSend

/-! Differentiation commutes with the additional endpoint heat.
Both the actual cumulant and the six-branch model have this property. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000


local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}





open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

theorem compact_derivative {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {F G : ℝ → X → ℂ} (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G))
    (h : ∀ s ∈ Ioo u v, ∀ p, HasDerivAt (fun r => F r p) (G s p) s)
    (ht : t ∈ Ioo u v) :
    HasDerivAt (fun r => ∫ p, F r p ∂ν) (∫ p, G t p ∂ν) t := by
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := u) (b := v) |>.prod (isCompact_univ (X := X)))|>.exists_bound_of_continuousOn hg.continuousOn
  have hc (r : ℝ) : Continuous (F r) := hf.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (G t) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hε (.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    he.aestronglyMeasurable (bound := fun _ => C) (.of_forall fun p s hs =>
      hC (s,p) ⟨Ioo_subset_Icc_self (hu hs),mem_univ _⟩)
    (integrable_const _) (.of_forall fun p s hs => h s (hu hs) p)).2

theorem sent_derivative {F G : ℝ → Ends (Fin n) → ℂ} (hd : 0 < d)
    (hf : Continuous (uncurry F)) (hg : Continuous (uncurry G))
    (h : ∀ s ∈ Ioo u v, ∀ p, HasDerivAt (fun r => F r p) (G s p) s)
    (ht : t ∈ Ioo u v) (p : Ends (Fin n)) :
    HasDerivAt (fun r => sent d (F r) p) (sent d (G t) p) t := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hc := (channel_second hd p).comp (continuous_snd (X := ℝ))
  exact compact_derivative (F := fun r z => PairHeat.channel d p z * F r z)
    (G := fun r z => PairHeat.channel d p z * G r z) (hc.mul hf) (hc.mul hg)
    (fun s hs z => (h s hs z).const_mul _) ht

theorem flow_sent (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16)
    (z : Record.Box) (t : ℝ) :
    sent d (flow (HeatVectors.a z) x t) = flow (HeatVectors.a z) y t := by
  funext p
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨by linarith,by linarith⟩
  have hh := sent_derivative hd (output_cont (HeatVectors.a z) x)
    (flow_cont (HeatVectors.a z) x) (fun s _ p => output_deriv _ _ s p) ht p
  simp_rw [output_sent _ _ hd he] at hh
  exact hh.unique (output_deriv _ _ _ _)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}

theorem generator_sent (h : Segment V D u v) (ht : t ∈ Ioo u v)
    (hd : 0 < d) (he : d+radiusTime x/16 = radiusTime y/16) :
    sent d (generator (n := n) μ (V t) (D t) x) = generator μ (V t) (D t) y := by
  have hc : Continuous (uncurry (fun r => tensor (I := Fin n) μ (V r) x)) :=
    Windowed.joint (n := n) (U := fun r _ => V r) μ (fun _ => h.value) x
  have hh (r : ℝ) : Limited (fun _ : Fin n => V r) := by
    obtain ⟨B,hB,hb⟩ := h.value.bound
    exact ⟨fun _ => h.value.meas r,B,hB,fun _ => hb r⟩
  funext p
  have hg := sent_derivative hd hc (h.cont μ x) (fun _ hs p => h.rate μ hs x p) ht p
  simp_rw [tensor_sent μ (hh _) hd he] at hg
  exact hg.unique (h.rate μ ht y p)

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
