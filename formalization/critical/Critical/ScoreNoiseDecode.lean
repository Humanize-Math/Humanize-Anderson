import Critical.ScoreNoiseProgram
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Reading the frozen masks from countably many observations

The code records real evaluations at a dense sequence. A Borel extension
of the inverse evaluation map recovers a continuous field on the actual
sample and assigns arbitrary values on invalid codes. On the auxiliary
smallness event the mask coincides with the smoothly clipped mask.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Set Real TopologicalSpace
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 550000

def encode (f : C(UnitTorus,ℝ)) (i : ℕ) := f (denseSeq UnitTorus i)

theorem embedding : MeasurableEmbedding encode := by
  have hc : Continuous encode := continuous_pi fun i =>
    continuous_eval_const (denseSeq UnitTorus i)
  apply hc.measurableEmbedding
  intro f g h
  exact DFunLike.coe_injective ((denseRange_denseSeq UnitTorus).equalizer
    f.continuous g.continuous h)

private theorem inverse_exists : ∃ f : (ℕ → ℝ) → C(UnitTorus,ℝ),
    Measurable f ∧ f ∘ encode = id :=
  embedding.exists_measurable_extend (measurable_id (α := C(UnitTorus,ℝ))) (fun _ => inferInstance)

def decode := inverse_exists.choose

theorem decode_measurable : Measurable decode := inverse_exists.choose_spec.1

theorem decode_encode (f : C(UnitTorus,ℝ)) : decode (encode f) = f :=
  congrFun inverse_exists.choose_spec.2 f

namespace Program
variable {q : Parameters} {T : Type} [MeasurableSpace T] {n : ℕ}
    {P : ProbabilityMeasure T} (d : Program q ℕ n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

def read (j : ℕ) (hj : j < n) (r : Fin (j+1) → ℕ → ℝ) : C(UnitTorus,ℝ) :=
  decode (fun i => q.N⁻¹*(d.stages j hj).t*r (Fin.last j) i)

theorem measurable_read (j : ℕ) (hj : j < n) : Measurable (d.read j hj) :=
  decode_measurable.comp (measurable_pi_lambda _ fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply (Fin.last j))))

def mask (j : ℕ) (hj : j < n) (r : Fin (j+1) → ℕ → ℝ) : C(UnitTorus,ℝ) :=
  ⟨fun y => ψ (d.read j hj r y), ψ_smooth.continuous.comp (d.read j hj r).continuous⟩

theorem measurable_mask (j : ℕ) (hj : j < n) : Measurable (d.mask j hj) := by
  apply Shield.measurable_field
  intro y
  exact ψ_smooth.continuous.measurable.comp
    ((continuous_eval_const y).measurable.comp (d.measurable_read j hj))

def noise (j : ℕ) (hj : j < n) (z : Space T) : C(UnitTorus,ℝ) :=
  let b := d.stages j hj
  ⟨fun y => q.N⁻¹*b.t*(d.ρ.φ.sample W (Real.sqrt b.t) (z.1 j) y).re,
    continuous_const.mul (Complex.continuous_re.comp (ContinuousMap.continuous _))⟩

theorem noise_ae (v : ℝ≥0) (j : ℕ) (hj : j < n) (x : UnitTorus) :
    ∀ᵐ z ∂Protocol.base P v, d.noise W j hj z x =
      q.N⁻¹*(d.stages j hj).t*W.evaluate (d.ρ.φ.test (d.stages j hj).sqrt_pos x) (z.1 j) := by
  have he := (Seed.projection P j).quasiMeasurePreserving.ae
    (d.ρ.φ.sample_ae W (d.stages j hj).sqrt_pos x)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
  change q.N⁻¹*(d.stages j hj).t*(d.ρ.φ.sample W
    (Real.sqrt (d.stages j hj).t) (z.1 j) x).re = _
  change d.ρ.φ.sample W (Real.sqrt (d.stages j hj).t) (z.1 j) x =
    (W.evaluate (d.ρ.φ.test (d.stages j hj).sqrt_pos x) (z.1 j) : ℂ) at hz
  rw [hz,Complex.ofReal_re]

def smoothed (j : ℕ) (hj : j < n) (z : Space T) : C(UnitTorus,ℝ) :=
  let b := d.stages j hj
  ⟨b.signal.smooth d.ρ b.sqrt_pos (d.protocol.displaced W j z),b.signal.smooth_continuous _ _ _⟩

theorem read_ae (hd : d.points = denseSeq UnitTorus) (v : ℝ≥0) (j : ℕ) (hj : j < n) :
    ∀ᵐ z ∂Protocol.base P v, d.read j hj (d.protocol.displaced W (j+1) z).1 =
      d.smoothed W j hj z + d.noise W j hj z := by
  filter_upwards [ae_all_iff.mpr (fun i => d.noise_ae W v j hj (d.points i))] with z hz
  unfold read
  refine (congrArg decode ?_).trans (decode_encode _)
  funext i
  change _ = d.smoothed W j hj z (denseSeq UnitTorus i) +
    d.noise W j hj z (denseSeq UnitTorus i)
  rw [← hd,hz i]
  exact d.displacement W j hj z i

theorem mask_ae (hd : d.points = denseSeq UnitTorus) (v : ℝ≥0) (j : ℕ) (hj : j < n) :
    ∀ᵐ z ∂Protocol.base P v, ‖d.noise W j hj z‖ ≤ 1/16 →
      d.mask j hj (d.protocol.displaced W (j+1) z).1 =
        (d.stages j hj).signal.mask d.ρ (d.stages j hj).sqrt_pos
          (fun _ => d.noise W j hj z) (d.protocol.displaced W j z) := by
  filter_upwards [d.read_ae W hd v j hj] with z hz
  intro hs
  ext y
  have hh : |d.noise W j hj z y| ≤ 1/16 := by
    rw [← Real.norm_eq_abs]
    exact ((d.noise W j hj z).norm_coe_le_norm y).trans hs
  change ψ (d.read j hj (d.protocol.displaced W (j+1) z).1 y) =
    ψ (d.smoothed W j hj z y + j₀ (d.noise W j hj z y))
  rw [hz,ContinuousMap.add_apply,j₀_small hh]

end Program
end Critical.ScoreNoise
