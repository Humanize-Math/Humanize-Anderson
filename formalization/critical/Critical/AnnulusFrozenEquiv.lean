import Critical.AnnulusAtlasMotion


noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenEquivFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 215000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annulusFrozenEquivSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenEquivBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩



variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings

variable {J : Type} (v : Readings a Γ I A) (d : Stencil Γ I n A)


/-- The noncanonical versions of the primitive cancel almost surely
when the same local experiment occurs in two lists. -/
theorem equal_term (u : Readings a Γ J A) (e : Stencil Γ J n A)
    (t : Γ) (p : I × I) (q : J × J)
    (hw : d.weight p.1 p.2 = e.weight q.1 q.2)
    (hd : d.denom p.1 = e.denom q.1)
    (hh : d.h p.2 t = e.h q.2 t)
    (hr : d.region p.1 t = e.region q.1 t)
    (hg : v.G p.1 t = u.G q.1 t) :
    (v.motion W d).term t p =ᵐ[ν₀] (u.motion W e).term t q := by
  have he : v.F W d p.1 t = u.F W e q.1 t := by
    unfold F
    rw [hr,hg]
  filter_upwards [(v.realize W d).local_test p.1 t,(v.realize W d).identity p.1 t,
    (u.realize W e).local_test q.1 t,(u.realize W e).identity q.1 t] with z h₁ h₂ h₃ h₄
  simp only [Motion.term,motion,h₁,h₂,h₃,h₄,hw,hd,hh,hr,he]

end Readings
end Raw
end Critical.Tangent.Cylindrical

