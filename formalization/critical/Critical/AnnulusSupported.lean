import Critical.AnnulusOffsets

/-! Local energy packets for motions of the full recorded noise. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularSupportedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]


namespace Offsets
variable {W} {a : Fin n → Channel} {b : Motion (ℕ → Ω) Γ I (Directions n)}
    {A : ℝ} (h : Offsets W a b ρ A)

def Inactive (l : ℕ) : Prop :=
  ∀ᵐ t ∂ρ, ∀ p ∈ b.active t,
    coord n l (b.h t p.2) = 0 ∧ ∀ u, coord n l (h.region t p.1 u) = 0

variable {h} {l : ℕ}

omit [IsFiniteMeasure ρ] in
private theorem inactive_term (t : Γ) (p : I × I) (hp : p ∈ b.active t)
    (hs : coord n l (b.h t p.2) = 0 ∧ ∀ u, coord n l (h.region t p.1 u) = 0) :
    ∀ᵐ z ∂ν₀, coord n l (b.term t p z) = 0 := by
  filter_upwards [(h.cells t p hp).identity] with z hz
  have hh : coord n l (b.primitive t p.1 z) = 0 := by rw [hz]; exact hs.2 _
  simp only [Motion.term,map_smul,map_sub,hh,hs.1,smul_zero,sub_zero]

omit [IsFiniteMeasure ρ] in
theorem Inactive.raw (hl : h.Inactive l) :
    ∀ᵐ t ∂ρ, ∀ᵐ z ∂ν₀, coord n l (b.raw t z) = 0 := by
  filter_upwards [hl] with t ht
  have hh : ∀ᵐ z ∂ν₀, ∀ p ∈ b.active t, coord n l (b.term t p z) = 0 :=
    (ae_ball_iff (b.active t).countable_toSet).mpr fun p hp => inactive_term t p hp (ht p hp)
  filter_upwards [hh] with z hz
  rw [Motion.raw,map_sum]
  exact Finset.sum_eq_zero hz

theorem Inactive.average (hl : h.Inactive l) :
    ∀ᵐ z ∂ν₀, coord n l (b.average ρ z) = 0 := by
  let G (p : (ℕ → Ω) × Γ) := coord n l (b.raw p.2 p.1)
  have hg : AEStronglyMeasurable G ((ν₀).prod ρ) :=
    (coord n l).continuous.comp_aestronglyMeasurable h.measured
  have hv : ∀ᵐ z ∂ν₀, ∀ᵐ t ∂ρ, hg.mk G (z,t) = 0 := by
    refine (Measure.ae_ae_comm (p := fun z t => hg.mk G (z,t) = 0)
      (measurableSet_eq_fun hg.stronglyMeasurable_mk.measurable measurable_const)).mpr ?_
    have he := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.ae_eq_mk)
    filter_upwards [hl.raw,he] with t ht he'
    filter_upwards [ht,he'] with z hz he''
    exact he''.symm.trans hz
  obtain ⟨c,_⟩ := h.pack
  filter_upwards [(c.aggregate.integrable (by norm_num)).prod_right_ae,
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk,hv] with z hz he hh
  rw [Motion.average,← (coord n l).integral_comp_comm hz]
  apply integral_eq_zero_of_ae
  filter_upwards [he,hh] with t ht hu
  exact ht.trans hu

end Offsets
end Channel
end Critical.Tangent.Cylindrical

