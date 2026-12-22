import PaperAlignment.ShapeTestChart
import PaperAlignment.ShapeCanonical
import PaperAlignment.BoundedWindow

/-! Any diagonal extraction of the centered finite data in a physical
chart characterizes the law. The exponential bound is at the comparison
scale, not a bound in the microscopic regulator. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory Trajectory.Chart
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}

def TestExtraction (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Chart) (u : ℝ) (ν : ℝ → Law) : Prop :=
  ∀ m : ℝ, ∀ i : ℕ → Cutoff, Tendsto i atTop (Cutoff.approach u) →
    let data := fun n => q.record (i n) (atMass φ W (i n) m)
    (∃ (p : ℕ → Record.Box) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (data ∘ σ) atTop (𝓝 p)) ∧
    ∀ p : ℕ → Record.Box, Tendsto data atTop (𝓝 p) →
      let ρ := fun j => (q.point j (p j)).law φ W
      (∀ η : Law, Tendsto (fun j => Paper.BL.ld (ρ j) η) atTop (𝓝 0) ↔ η = ν m) ∧
      ∀ᶠ j in atTop,
        Paper.BL.ld (ν m) (ρ j) ≤ Real.exp (-(q.rate/2) * scale j) ∧
        ∀ f : Fourier →L[ℝ] ℝ,
          ‖characteristicAt (ν m) f - characteristicAt (ρ j) f‖ ≤
            2*(1+‖f‖)*Real.exp (-(q.rate/2) * scale j)

theorem extracted_tests (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :
    ∃ (Q : ProbabilityMeasure (ℕ → ℝ))
      (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure (ℕ → ℝ)))
      (q : Chart) (b : ℝ), 0 < b ∧ Nonempty (q.FixedObservations φ V u b) ∧
      0 < q.rate ∧ TestExtraction φ (Seed.copy V 0) q u (laws φ W u) := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hv := Trajectory.Chart.motion_complete φ V hT
  obtain ⟨b,hb,hh⟩ := (hv.selected (u:=u) hT).observations hT
  obtain ⟨_,q,hq,_⟩ := hh.exists
  refine ⟨Q,V,q,b,hb,⟨hq⟩,hb.trans_le hq.speed,?_⟩
  let U := Seed.copy V 0
  let S := Trajectory.scheme (q.model φ U) φ U u
  let T := Paper.BL.scheme S
  obtain ⟨l⟩ := hq.estimates
  let h := Paper.BL.localEstimates φ U S l
  have hw := (family φ W u).windowLimit.change_noise U
  intro m i hi data
  refine ⟨CompactSpace.tendsto_subseq data,?_⟩
  intro p hp ρ
  have he : centeredData T φ U m ∘ i = data := by
    funext n
    change q.record (i n) ((q.plan (i n)).base + (i n).width *
      ((atMass φ U (i n) m - (q.plan (i n)).base)/(i n).width)) = q.record (i n) (atMass φ U (i n) m)
    have := (i n).width_pos.ne'
    field_simp
  have hrep := extracted_data h hw m i hi (p:=p) (by rwa [he])
  have hd : ∀ᶠ j in atTop, Paper.BL.ld (laws φ W u m) (ρ j) ≤ T.error j := hrep.2
  have hl := (physical_estimates φ U Paper.BL.homeo T h).finite.approximation.small
  have hc : Tendsto (fun j => Paper.BL.ld (ρ j) (laws φ W u m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => Paper.BL.nonneg _ _) ?_
    filter_upwards [hd] with j hj
    rwa [Paper.BL.comm]
  let e := Paper.BL.homeo (Z:=Fourier)
  have hc' : Tendsto (e.symm ∘ ρ) atTop (𝓝 (e.symm (laws φ W u m))) :=
    tendsto_iff_dist_tendsto_zero.mpr hc
  have hc'' : Tendsto ρ atTop (𝓝 (laws φ W u m)) := by
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
      (e.continuous.tendsto _).comp hc'
  refine ⟨finite_test hc'',?_⟩
  filter_upwards [hd] with j hj
  refine ⟨hj,fun f => ?_⟩
  exact (characteristic_bound _ _ f).trans (mul_le_mul_of_nonneg_left hj (by positivity))

end Critical.Shape
end
