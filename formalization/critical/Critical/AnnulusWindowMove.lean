import Critical.AnnulusWindowProjection

/-! Measurability of moving spatial windows in the strong operator topology. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularWindowMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





variable {Γ : Type} [MeasurableSpace Γ] {S : Γ → Set UnitTorus}

theorem measurable_field {V : Γ → RealTorusL2} {F : Γ × UnitTorus → ℝ} (hf : Measurable F)
    (he : ∀ t, ∀ᵐ z ∂(volume : Measure UnitTorus), V t z = F (t,z)) :
    StronglyMeasurable V := by
  obtain ⟨b⟩ := real_basis
  have hc (i) : Measurable (fun t => b.repr (V t) i) := by
    let G (q : Γ × UnitTorus) := ⟪b i q.2,F q⟫_ℝ
    have hg : Measurable G := by
      have hh : Continuous (fun p : ℝ × ℝ => ⟪p.1,p.2⟫_ℝ) :=
        continuous_fst.inner continuous_snd
      exact hh.measurable.comp (((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd).prodMk hf)
    have hh : (fun t => b.repr (V t) i) =
        fun t => ∫ z, G (t,z) ∂(volume : Measure UnitTorus) := by
      funext t
      rw [HilbertBasis.repr_apply_apply,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he t] with z hz
      exact congrArg (fun r => ⟪b i z,r⟫_ℝ) hz
    rw [hh]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℕ))
    (f:=fun s t => ∑ i ∈ s, b.repr (V t) i • b i) (fun s => ?_)
    (tendsto_pi_nhds.mpr fun t => b.hasSum_repr (V t))
  exact Finset.stronglyMeasurable_sum _ fun i _ =>
    (hc i).stronglyMeasurable.smul stronglyMeasurable_const

theorem cut_moves (hs : ∀ t, MeasurableSet (S t))
    (hm : MeasurableSet {q : Γ × UnitTorus | q.2 ∈ S q.1}) (u : RealTorusL2) :
    StronglyMeasurable (fun t => cut (S t) (hs t) u) := by
  refine measurable_field (((Lp.stronglyMeasurable u).measurable.comp measurable_snd).indicator hm)
    (fun t => ?_)
  filter_upwards [cut_ae (S t) (hs t) u] with z hz
  by_cases hh : z ∈ S t <;> simp [hz,hh]

theorem cell_moves (hs : ∀ t, MeasurableSet (S t))
    (hm : MeasurableSet {q : Γ × UnitTorus | q.2 ∈ S q.1}) :
    StronglyMeasurable (fun t => normalizedCell (S t) (hs t)) := by
  have hh : StronglyMeasurable (fun t => probeCell (S t) (hs t)) := by
    refine measurable_field ((measurable_const (a:=(1:ℝ))).indicator hm) (fun t => ?_)
    filter_upwards [probeCell_ae (S t) (hs t)] with z hz
    by_cases h : z ∈ S t <;> simp [hz,h]
  exact hh.norm.measurable.inv.stronglyMeasurable.smul hh

namespace Window
variable {w : Γ → Window n}

theorem moving (hw : ∀ t, (w t).OpenSlot)
    (h : ∀ i, MeasurableSet {p : Γ × UnitTorus | p.2 ∈ (w p.1).S i}) :
    Channel.Moving (fun t => includeNoise (hw t)) := by
  intro u
  simp_rw [restrict_eq]
  have hm : Measurable (fun t i => cut ((w t).S i) ((w t).measured i) (u i)) :=
    measurable_pi_lambda _ fun i =>
      (cut_moves (S:=fun t => (w t).S i) (fun t => (w t).measured i) (h i) (u i)).measurable
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin n => RealTorusL2)).comp_stronglyMeasurable
    hm.stronglyMeasurable

end Window
end Critical.Tangent.Cylindrical.Local

