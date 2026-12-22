import Critical.AnnulusProjectSource
import Critical.AnnulusProjectCenter
import Critical.AnnulusAtlasRestrict
import Critical.AnnulusAtlasMotion

/-! Measured random readings with arbitrary extra randomness. The good set may test future radii. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularProjectScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularProjectScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularProjectScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


structure Scan (Ω Γ I : Type) [MeasurableSpace Ω] [MeasurableSpace Γ] (A : ℝ) where
  G : I → Γ → (ℕ → Ω) → ℝ
  measured : ∀ i, Measurable (Function.uncurry (G i))
  bound : ∀ i t z, |G i t z| ≤ Real.exp (10*A)

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)

def rebuild := Rebuild.create ν₀ (full_measurable W a)

def readings : Readings a Γ I A where
  G i t := (rebuild W a).average (b.G i t)
  measured i := (rebuild W a).averaged (b.measured i)
  bound i t := (rebuild W a).bounded (b.bound i t)

theorem weighted (d : Stencil Γ I n A) (i : I) (t : Γ) {g : Tape a → ℝ}
    (hg : Measurable g) {K : ℝ} (hk : ∀ x, |g x| ≤ K) :
    let X := Raw.localField W a (d.region i t)
    (∫ z, g (X z) * (b.readings W a).G i t (full W a z) ∂ν₀) =
      ∫ z, g (X z) * b.G i t z ∂ν₀ := by
  intro X
  obtain ⟨V,hV,he⟩ := restrict_from_source W a (d.region i t)
  have hf : Measurable (b.G i t) := (b.measured i).comp (measurable_const.prodMk measurable_id)
  have hh := (rebuild W a).identity hf (b.bound i t) (hg.comp hV) (fun u => hk (V u))
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [Function.comp_apply,hz]
    rfl
  · apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [Function.comp_apply,hz]

theorem conditional_row (d : Stencil Γ I n A) (i : I) (t : Γ) {g : Tape a → ℝ}
    (hg : Measurable g) {K : ℝ} (hk : ∀ x, |g x| ≤ K) :
    let X := Raw.localField W a (d.region i t)
    let Y := ((b.readings W a).motion W d).localY t i
    (∫ z, g (X z) * Y z ∂ν₀) = (∫ z, g (X z) * b.G i t z ∂ν₀) -
      (∫ z, g (X z) ∂ν₀) * (∫ z, b.G i t z ∂ν₀) := by
  intro X Y
  let v := b.readings W a
  have hf : Measurable (v.G i t) := (v.measured i).comp (measurable_const.prodMk measurable_id)
  have h₀ : (∫ z, v.G i t (full W a z) ∂ν₀) = ∫ z, b.G i t z ∂ν₀ := by
    simpa only [one_mul,v] using b.weighted W a d i t (g:=fun _ => 1)
      measurable_const (K:=1) (fun _ => by norm_num)
  have he := Conditional.centered_identity (full_test W a)
    (Raw.local_test W a (d.region i t)) hf (v.bound i t) hg hk
  refine Eq.trans ?_ (he.trans (congrArg₂ (· - ·) (b.weighted W a d i t hg hk)
    (congrArg (fun x => (∫ z, g (X z) ∂ν₀) * x) h₀)))
  apply integral_congr_ae
  filter_upwards [(v.realize W d).local_test i t] with z hz
  exact congrArg (fun x => g (X z) * x) hz

end Scan
end Raw
end Critical.Tangent.Cylindrical

