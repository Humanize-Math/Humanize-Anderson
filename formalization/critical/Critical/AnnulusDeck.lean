import Critical.AnnulusSample
import Critical.AnnulusProduct
import Critical.AnnulusFactor

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularDeckFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


structure Channel where
  φ : UnitTorusMollifier
  ε : ℝ
  pos : 0 < ε

namespace Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : Channel)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

abbrev signal := LinearNoise.space (smoothing d.φ d.pos)

instance borel_signal (d : Channel) : BorelSpace d.signal := Subtype.borelSpace _

instance countable_signal (d : Channel) : SecondCountableTopology d.signal :=
  (show Topology.IsInducing (fun x : d.signal => x.val) from ⟨rfl⟩).secondCountableTopology

instance complete_signal (d : Channel) : CompleteSpace d.signal :=
  (LinearNoise.space_closed (smoothing d.φ d.pos)).completeSpace_coe

def sample (z : Ω) : d.signal :=
  LinearNoise.restrict (smoothing d.φ d.pos) (realSample W d.φ d.ε z)

theorem measured : Measurable (d.sample W) :=
  (LinearNoise.restrict_measurable _).comp (realSample_measurable W _ _)

theorem read (i : ℕ) : ∀ᵐ z ∂ν₀, (d.sample W (z i)).val =
    realSample (Seed.copy W i) d.φ d.ε z := by
  have he := (sampleNoise W d.φ d.pos).restricted_value (realSample_two W d.φ d.pos)
  filter_upwards [(Seed.projection P i).quasiMeasurePreserving.ae he,
    Seed.copy_sample W d.φ i d.pos] with z hz h
  refine hz.trans ?_
  ext x
  exact congrArg (fun f : C(UnitTorus,ℂ) => (f x).re) h.symm

def lift : RealTorusL2 →L[ℝ] d.signal := LinearNoise.reduced (smoothing d.φ d.pos)

theorem lift_bound : ‖d.lift‖ ≤ ‖tests d.φ d.pos‖ := by
  rw [lift,LinearNoise.reduced_norm]
  exact smoothing_norm d.φ d.pos

variable {n : ℕ} (a : Fin n → Channel)
abbrev Bundle := ∀ i, (a i).signal

def record (z : ℕ → Ω) : Bundle a := fun i => (a i).sample W (z i)

theorem read_all : ∀ᵐ z ∂ν₀, ∀ i, (record W a z i).val =
    realSample (Seed.copy W i.val) (a i).φ (a i).ε z :=
  ae_all_iff.mpr fun i => (a i).read W i

theorem record_measurable : Measurable (record W a) :=
  measurable_pi_lambda _ fun i => ((a i).measured W).comp (measurable_pi_apply _)

theorem record_rich : Rich ((ν₀).map (record W a)) :=
  rich_tape P (fun i => (a i).measured W) (fun i => sample_rich W (a i).φ (a i).pos)

end Channel
end Critical.Tangent.Cylindrical
