import Critical.ResetRMSBound

/-! Taking an integer endpoint in the microscopic mean square estimate.
A solution in the limiting program may have no common positive radius
with the solutions along the sequence. Enlarge before taking the limit. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Topology

private theorem restricted_cont {E : Set UnitTorus} (hE : MeasurableSet E) :
    Continuous (restrictedTorusL2 E hE) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v => ?_)
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  have hu : ⇑(restrictedTorusL2 E hE u) =ᵐ[ν] E.indicator u := MemLp.coeFn_toLp _
  have hv : ⇑(restrictedTorusL2 E hE v) =ᵐ[ν] E.indicator v := MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (restrictedTorusL2 E hE u) (restrictedTorusL2 E hE v),
    Lp.coeFn_sub u v,hu,hv] with z h h' hu' hv'
  rw [h,h',Pi.sub_apply,Pi.sub_apply,hu',hv']
  by_cases hz : z ∈ E <;> simp [hz]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {β M t : ℝ} {a : ℕ → ℝ} {v : ℕ → Z → UnitTorusL2} {u : Z → UnitTorusL2}

theorem GoodRMS.limit (ha : Tendsto a atTop (𝓝 M))
    (hv : ∀ᵐ z ∂μ, Tendsto (fun n => v n z) atTop (𝓝 (u z)))
    (h : ∀ n, GoodRMS μ (v n) t β (a n)) :
    GoodRMS μ u t β M := by
  choose E hE hp he using h
  let T (k : ℕ) := ⋂ n ≥ k, E n
  have ht (k : ℕ) : MeasurableSet (T k) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hE n
  have hm : Monotone T := by
    intro k l hkl z hz
    simp only [T,mem_iInter] at hz ⊢
    exact fun n hn => hz n (hkl.trans hn)
  have hc : Continuous miss := by unfold miss; fun_prop
  have hd : μ.real (⋃ k, T k) ≤ miss M := by
    have hu := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hm)
    refine le_of_tendsto hu (.of_forall fun k => ?_)
    refine ge_of_tendsto (hc.continuousAt.tendsto.comp ha) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hs : T k ⊆ E n := iInter₂_subset n hn
    exact (measureReal_mono hs).trans (hp n)
  let X := {z | ¬Tendsto (fun n => v n z) atTop (𝓝 (u z))}
  have hx : μ X = 0 := ae_iff.mp hv
  refine ⟨toMeasurable μ X ∪ ⋃ k, T k,
    (measurableSet_toMeasurable μ X).union (MeasurableSet.iUnion ht),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [Measure.real,measure_toMeasurable,hx,ENNReal.toReal_zero,zero_add]
    exact hd
  intro z hz x
  have hy : Tendsto (fun n => v n z) atTop (𝓝 (u z)) :=
    Classical.byContradiction fun hh => hz (.inl (subset_toMeasurable μ X hh))
  have hr := ((restricted_cont (E := Metric.ball x (Real.sqrt t))
    measurableSet_ball).continuousAt.tendsto.comp hy).norm.pow 2
  have hs : Continuous (fun w : ℝ => (25*Real.sqrt t)^4*Real.exp (β*w/200)) := by fun_prop
  rw [← restrictedTorusL2_norm_sq measurableSet_ball]
  by_contra! hbad
  have hf := (hs.continuousAt.tendsto.comp ha).eventually_lt hr hbad
  obtain ⟨k,hk⟩ := eventually_atTop.1 hf
  apply hz
  refine .inr (mem_iUnion.mpr ⟨k,?_⟩)
  simp only [T,mem_iInter]
  intro n hn
  by_contra hne
  have h' := he n z hne x
  rw [← restrictedTorusL2_norm_sq measurableSet_ball] at h'
  exact not_lt_of_ge h' (hk n hn)

end Critical.Shield.Reset
