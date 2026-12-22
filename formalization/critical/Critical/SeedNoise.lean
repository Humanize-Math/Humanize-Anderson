import FixedMass.ScreeningSupply
import FixedMass.DistributionLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A common supply of independent seed noises

Coordinate zero provides the original field. Coordinate j+1 provides
the fresh noise of layer j. The construction also preserves the laws of
the continuous mollified versions, which are specified only almost surely.
-/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory ProbabilityTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def product (P : ProbabilityMeasure Ω) : ProbabilityMeasure (ℕ → Ω) :=
  ⟨Measure.infinitePi (fun _ : ℕ => (P : Measure Ω)), inferInstance⟩

theorem projection (P : ProbabilityMeasure Ω) (j : ℕ) :
    MeasurePreserving (fun x : ℕ → Ω => x j) (product P : Measure (ℕ → Ω)) (P : Measure Ω) := by
  refine ⟨measurable_pi_apply j, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  have h : (fun x : ℕ → Ω => x j) ⁻¹' s =
      Set.pi (↑({j} : Finset ℕ)) (fun _ => s) := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  exact (Measure.infinitePi_pi (μ := fun _ : ℕ => (P : Measure Ω))
    (s := {j}) (t := fun _ => s) (fun _ _ => hs)).trans (Finset.prod_singleton _ _)

theorem projection_law (P : ProbabilityMeasure Ω) (j : ℕ) :
    (product P : Measure (ℕ → Ω)).map (fun x => x j) = (P : Measure Ω) :=
  (projection P j).map_eq

theorem projections_independent (P : ProbabilityMeasure Ω) :
    iIndepFun (fun j (x : ℕ → Ω) => x j) (product P : Measure (ℕ → Ω)) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hs
  have h : (⋂ j ∈ S, (fun x : ℕ → Ω => x j) ⁻¹' sets j) = Set.pi (↑S) sets := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => (P : Measure Ω))
    (s := S) (t := sets) hs).trans ?_
  exact Finset.prod_congr rfl fun j hj =>
    ((projection P j).measure_preimage (hs j hj).nullMeasurableSet).symm

variable {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def copy (j : ℕ) :
    WhiteNoiseLaw (volume : Measure UnitTorus) (product P : Measure (ℕ → Ω)) :=
  W.pullback (projection P j)

theorem copy_evaluate (j : ℕ) (f : RealTorusL2) (x : ℕ → Ω) :
    (copy W j).evaluate f x = W.evaluate f (x j) := rfl

theorem independent_evaluate (f : ℕ → RealTorusL2) :
    iIndepFun (fun j => (copy W j).evaluate (f j)) (product P : Measure (ℕ → Ω)) :=
  (projections_independent P).comp (fun j => W.evaluate (f j)) (fun j => W.measurable_evaluate (f j))

theorem copy_sample (φ : UnitTorusMollifier) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    φ.sample (copy W j) ε =ᵐ[(product P : Measure (ℕ → Ω))]
      (φ.sample W ε ∘ fun x => x j) := by
  let d := TopologicalSpace.denseSeq UnitTorus
  have he (m : ℕ) : ∀ᵐ x ∂(product P : Measure (ℕ → Ω)),
      φ.sample (copy W j) ε x (d m) = φ.sample W ε (x j) (d m) := by
    filter_upwards [φ.sample_ae (copy W j) hε (d m),
      (projection P j).quasiMeasurePreserving.ae (φ.sample_ae W hε (d m))] with x hx hx'
    exact hx.trans hx'.symm
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    (φ.sample (copy W j) ε x).continuous (φ.sample W ε (x j)).continuous (funext hx))

theorem copy_law (φ : UnitTorusMollifier) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (product P : Measure (ℕ → Ω)).map (φ.sample (copy W j) ε) =
      (P : Measure Ω).map (φ.sample W ε) := by
  rw [Measure.map_congr (copy_sample W φ j hε),
    ← Measure.map_map (φ.measurable_sample W ε) (projection P j).measurable,
    (projection P j).map_eq]

theorem independent_sample (φ : UnitTorusMollifier) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) :
    iIndepFun (fun j => φ.sample (copy W j) (ε j)) (product P : Measure (ℕ → Ω)) :=
  ((projections_independent P).comp (fun j => φ.sample W (ε j))
    (fun _ => φ.measurable_sample W _)).congr (fun j => (copy_sample W φ j (hε j)).symm)

end Critical.Seed
