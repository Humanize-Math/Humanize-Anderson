import Critical.AnnulusDeck
import Critical.TransitArcLegFull

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance arcLegReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


namespace Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : Channel)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Shield.Alarm.OffBall LinearFlow.Meter

def codeIndex (d : Channel) (l : ℕ) : RawTest univ :=
  ⟨d.φ.test d.pos (denseSeq UnitTorus l), .of_forall fun x hx => (hx (mem_univ x)).elim⟩

def readNoise (i : ℕ) (u : localNoise univ) : d.signal :=
  LinearNoise.restrict (smoothing d.φ d.pos) (ScoreNoise.decode (fun l => u (i,d.codeIndex l)))

theorem readNoise_meas (i : ℕ) : Measurable (d.readNoise i) :=
  (LinearNoise.restrict_measurable _).comp (ScoreNoise.decode_measurable.comp
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _))

theorem readNoise_ae (i : ℕ) :
    ∀ᵐ z ∂ν₀, d.readNoise i (rawRead W univ z) = d.sample W (z i) := by
  let c := sampleNoise W d.φ d.pos
  have he (l : ℕ) : ∀ᵐ z ∂ν₀,
      ScoreNoise.encode (realSample W d.φ d.ε (z i)) l =
        rawRead W univ z (i,d.codeIndex l) :=
    (Seed.projection P i).quasiMeasurePreserving.ae (c.observed l)
  filter_upwards [ae_all_iff.mpr he] with z hz
  rw [readNoise,← funext hz,ScoreNoise.decode_encode]
  rfl

variable {n : ℕ} (a : Fin n → Channel)

def readBundle (u : localNoise univ) : Bundle a := fun i => (a i).readNoise i.val u

theorem readBundle_meas : Measurable (readBundle a) :=
  measurable_pi_lambda _ fun i => (a i).readNoise_meas _

theorem readBundle_ae : ∀ᵐ z ∂ν₀, readBundle a (rawRead W univ z) = record W a z := by
  filter_upwards [ae_all_iff.mpr (fun i => (a i).readNoise_ae W i.val)] with z hz
  exact funext hz

end Channel
end Critical.Tangent.Cylindrical
