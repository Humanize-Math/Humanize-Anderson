import Critical.AnnulusProjectScan
import Critical.AnnulusCells

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance frozenScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance frozenScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frozenScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)

def project := Rebuild.create ν₀ (Channel.record_measurable W a)

def frozen (i : I) (t : Γ) := (project W a).average (b.G i t)

theorem frozen_bounded (i : I) (t : Γ) (y : Bundle a) :
    |b.frozen W a i t y| ≤ Real.exp (10*A) :=
  (project W a).bounded (b.bound i t) y

theorem frozen_second (i : I) (t : Γ) :
    Integrable (fun z => b.frozen W a i t (Channel.record W a z)^2) ν₀ ∧
    (∫ z, b.frozen W a i t (Channel.record W a z)^2 ∂ν₀) ≤ Real.exp (20*A) := by
  let f := fun z => b.frozen W a i t (Channel.record W a z)^2
  have hm : Measurable f :=
    (((project W a).averaged (b.measured i)).comp
      ((measurable_const (a:=t)).prodMk (Channel.record_measurable W a))).pow_const _
  have hb (z) : f z ≤ Real.exp (20*A) := by
    refine (sq_le_sq.mpr ((b.frozen_bounded W a i t _).trans (le_abs_self _))).trans_eq ?_
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hi : Integrable f ν₀ :=
    (integrable_const (Real.exp (20*A))).mono' hm.aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f z from sq_nonneg _)]
        exact hb z)
  refine ⟨hi,(integral_mono hi (integrable_const _) hb).trans_eq ?_⟩
  rw [integral_const,measureReal_univ_eq_one,one_smul]

def observations : Stencil.Observations W a Γ I A where
  G := b.frozen W a
  measured i := (project W a).averaged (b.measured i)
  second i t := (b.frozen_second W a i t).1
  cost i t := (b.frozen_second W a i t).2

theorem frozen_average (i : I) (t : Γ) {g : Bundle a → ℝ}
    (hg : Measurable g) {K : ℝ} (hk : ∀ x, |g x| ≤ K) :
    (∫ z, g (Channel.record W a z) * (b.observations W a).G i t (Channel.record W a z) ∂ν₀) =
      ∫ z, g (Channel.record W a z) * b.G i t z ∂ν₀ :=
  (project W a).identity ((b.measured i).comp
    ((measurable_const (a:=t)).prodMk measurable_id)) (b.bound i t) hg hk

end Scan
end Raw
end Critical.Tangent.Cylindrical
