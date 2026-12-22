import Critical.AnnulusFreeTwinAverage
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
set_option maxHeartbeats 550000

variable {Ω : Type} {E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E]
    {M : ℝ} {S : Set Ω}

variable {a b : ℝ} {Y : Ω → E}

omit [StandardBorelSpace Ω] in
theorem flaw_cost (hS : MeasurableSet S) (ha : 0 ≤ a)
    (hs : μ.real S ≤ a^256) : Bound μ 256 (flaw S) a := by
  have he : (fun z => ‖flaw S z‖ ^ 256) = flaw S := by
    funext z
    by_cases hz : z ∈ S <;> simp [flaw,hz]
  have hi : Integrable (flaw S) μ := (integrable_const _).indicator hS
  refine Bound.of_moment (by decide) ha hi.1 ?_ ?_
  · rwa [he]
  rw [he,flaw,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  exact hs

private theorem hold_half : ENNReal.HolderTriple 256 256 128 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem paired_price {Z : Ω → ℝ} (hz : Bound μ 256 Z a)
    (hy : Bound μ 256 Y b) :
    Bound μ 128 (fun z => Z z * ‖Y z‖) (a*b) := by
  letI := hold_half
  refine ⟨mul_nonneg hz.pos hy.pos, hz.measured.mul hy.measured.norm,?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p:=256) (q:=256) (r:=128)
    hy.measured.norm hz.measured
  rw [ENNReal.ofReal_mul hz.pos]
  simpa only [Nat.cast_ofNat,Pi.smul_apply,smul_eq_mul] using
    (le_trans h (mul_le_mul (show eLpNorm Z 256 μ ≤ ENNReal.ofReal a by
      simpa only [Nat.cast_ofNat] using hz.upper)
      (show eLpNorm (fun z => ‖Y z‖) 256 μ ≤ ENNReal.ofReal b by
        simpa only [Nat.cast_ofNat] using hy.norm.upper) bot_le bot_le))

theorem twin_penalty (hm : m ≤ m₀)
    (hS : MeasurableSet S) (ha : 0 ≤ a) (hs : μ.real S ≤ a^256)
    (hM : 0 ≤ M) (hy : Bound μ 256 Y b) :
    Bound μ 128 (fun z => 2*M*(2*flaw S z + μ[flaw S | m] z)*‖Y z‖)
      (2*M*(2*a+a)*b) := by
  have hf := flaw_cost hS ha hs
  have he := ((hf.scale 2).add (Twin.saved hf (by decide) hm) (by decide)).scale (2*M)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at he
  exact paired_price he hy

end Critical.Tangent.FreeSum
