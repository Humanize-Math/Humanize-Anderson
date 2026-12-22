import PaperAlignment.ShapeMatch
import Critical.Corollary

/-! Identification by bounded Lipschitz tests at finite cutoffs. The statement
applies also to any approximation with vanishing comparison errors. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

variable {ν : ℝ → Law} {u : ℝ}

theorem finite_test {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → Law}
    {μ : Law} (h : Tendsto ρ l (𝓝 μ)) (η : Law) :
    Tendsto (fun n => Paper.BL.ld (ρ n) η) l (𝓝 0) ↔ η = μ := by
  let e := Paper.BL.homeo (Z := Fourier)
  have he := (e.symm.continuous.tendsto _).comp h
  change Tendsto (fun n => dist (e.symm (ρ n)) (e.symm η)) l (𝓝 0) ↔ _
  rw [← tendsto_iff_dist_tendsto_zero]
  constructor
  · intro hn
    exact e.symm.injective (tendsto_nhds_unique hn he)
  · rintro rfl
    exact he

def atCutoff (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u m ε : ℝ) :=
  let i := Cutoff.exactCutoff u ε
  physicalLaw φ W i (atMass φ W i m)

theorem characteristic (hν : WindowLimit φ W u ν) (m : ℝ) (η : Law) :
    Tendsto (fun ε => Paper.BL.ld (atCutoff φ W u m ε) η) (𝓝[>] 0) (𝓝 0) ↔ η = ν m := by
  let i := Cutoff.exactCutoff u
  have ht : Tendsto (fun ε => (i ε,atMass φ W (i ε) m)) (𝓝[>] 0)
      (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨Cutoff.exactCutoff_tendsto u,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact finite_test ((hν.weak m).comp ht) η

theorem characteristic_shadow (hν : WindowLimit φ W u ν) {m : ℝ}
    {i : ℕ → Cutoff} (hi : Tendsto i atTop (Cutoff.approach u))
    {ρ : ℕ → Law}
    (hd : Tendsto (fun n => Paper.BL.ld
      (physicalLaw φ W (i n) (atMass φ W (i n) m)) (ρ n)) atTop (𝓝 0)) (η : Law) :
    Tendsto (fun n => Paper.BL.ld (ρ n) η) atTop (𝓝 0) ↔ η = ν m := by
  have ht : Tendsto (fun n => (i n,atMass φ W (i n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  exact finite_test (close_laws ((hν.weak m).comp ht) hd) η

end Critical.Shape
