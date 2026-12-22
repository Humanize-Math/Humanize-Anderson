import Critical.AnnulusVersions
import Critical.ScoreNoiseWiener

/-! Simultaneous realizations of all the localized recorded fields. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularWienerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance AnnulusWienerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance AnnulusWienerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


variable {Γ : Type} [MeasurableSpace Γ]

def scalarSample (f : Directions n) (z : ℕ → Ω) :=
  ∑ i : Fin n, ScoreNoise.pair W (f i) (z i)

theorem scalarSample_ae (f : Directions n) :
    scalarSample W f =ᵐ[ν₀] (joint W n).read f := by
  have hh (i : Fin n) : ∀ᵐ z ∂ν₀, ScoreNoise.pair W (f i) (z i) = W.evaluate (f i) (z i) :=
    (Seed.projection P i).quasiMeasurePreserving.ae (ScoreNoise.pair_ae W (f i))
  filter_upwards [ae_all_iff.mpr hh] with z hz
  exact Finset.sum_congr rfl fun i _ => hz i

theorem scalarSample_measurable {F : Γ → Directions n} (hf : StronglyMeasurable F) :
    Measurable (fun p : Γ × (ℕ → Ω) => scalarSample W (F p.1) p.2) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have hi : Measurable (fun t => F t i) := by
    simp_rw [← coord_apply]
    exact ((coord n i).continuous.comp_stronglyMeasurable hf).measurable
  exact (ScoreNoise.pair_measurable W).comp
    ((hi.comp measurable_fst).prodMk ((measurable_pi_apply i.val).comp measurable_snd))

def project (k : RealTorusL2 →ₗᵢ[ℝ] Directions n) (f : Directions n) :=
  k (k.toContinuousLinearMap.adjoint f)

def Moving (k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n) : Prop :=
  ∀ f, StronglyMeasurable (fun t => project (k t) f)

variable {a : Fin n → Channel} {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}

theorem projected_field (j : RealTorusL2 →ₗᵢ[ℝ] Directions n) (L : Bundle a →L[ℝ] ℝ) :
    ∀ᵐ z ∂ν₀, scalarSample W (project j (probe (inject a) L)) z = L (localField W a j z) := by
  have he := (local_test W a j).linear L
  rw [Projection.local_probe,projection_probe] at he
  exact (scalarSample_ae W _).trans he

theorem Moving.field (e : Moving k) (a : Fin n → Channel) :
    ∃ V : Γ × (ℕ → Ω) → Bundle a, Measurable V ∧
      ∀ t, ∀ᵐ z ∂ν₀, V (t,z) = localField W a (k t) z := by
  refine joint_sections (P:=ν₀) (fun t => localField W a (k t)) ?_
  intro L
  refine ⟨fun p => scalarSample W (project (k p.1) (probe (inject a) L)) p.2,
    scalarSample_measurable W (e (probe (inject a) L)),fun t => ?_⟩
  exact projected_field W (a:=a) (k t) L

end Channel
end Critical.Tangent.Cylindrical

