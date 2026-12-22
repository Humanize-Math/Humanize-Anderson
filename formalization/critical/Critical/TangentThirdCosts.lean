import Critical.TangentThirdLinear


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Origin Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b g H K : ℝ}
variable {μ}

theorem Price.initial {L : Velocity E →ₗ[ℝ] (I → ℂ)}
    (h : ∀ x, ∃ d, Price s d (L x)) :
    InitialCost (fun x => charge s (L x)) := by
  constructor
  · intro x y
    obtain ⟨_,hx⟩ := h x
    obtain ⟨_,hy⟩ := h y
    rw [map_add]
    exact (hx.sharp.add hy.sharp).upper
  · intro c x
    obtain ⟨_,hx⟩ := h x
    rw [map_smul]
    exact (hx.sharp.scale c).upper

theorem Price.columns {L : Velocity E →ₗ[ℝ] (I → ℂ)}
    (hg : 0 < g) (ht : Price s H (L (1,a,b,0))) (hm : Price s K (L (0,1,0,0)))
    (hn : Price s K (L (0,0,g,0))) (hk : ∀ v, Price s (K*‖v‖) (L (0,0,0,v))) :
    Columns (fun x => charge s (L x)) a b g H K := by
  refine ⟨Price.initial ?_,ht.upper,hm.upper,hn.upper,fun v => (hk v).upper⟩
  rintro ⟨l,m,t,u⟩
  have he : (l,m,t,u) = l • (1,a,b,0) + (m-l*a) • (0,1,0,0) +
      ((t-l*b)/g) • (0,0,g,0) + ((0,0,0,u) : Velocity E) := by
    simp [Prod.smul_mk,hg.ne']
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  exact ⟨_,(((ht.scale l).add (hm.scale (m-l*a))).add (hn.scale ((t-l*b)/g))).add (hk u)⟩

namespace System

variable (b₀ : System Ω (Velocity E))

def cost (μ : Measure Ω) (s : ℝ) (x : Velocity E) : ℝ := charge s (b₀.readings μ x)

structure Initial (μ : Measure Ω) (s a b g H K : ℝ) : Prop where
  length : Price s H (b₀.readings μ (1,a,b,0))
  mass : Price s K (b₀.readings μ (0,1,0,0))
  noise : Price s K (b₀.readings μ (0,0,g,0))
  kinetic : ∀ v, Price s (K*‖v‖) (b₀.readings μ (0,0,0,v))

variable {b₀}

theorem Initial.columns (h : b₀.Initial μ s a b g H K) (hg : 0 < g) (hh : b₀.Good μ) :
    Columns (b₀.cost μ s) a b g H K := by
  obtain ⟨L,hL⟩ := hh.linear
  unfold cost
  rw [← funext hL]
  refine Price.columns hg ?_ ?_ ?_ ?_
  · rw [hL]; exact h.length
  · rw [hL]; exact h.mass
  · rw [hL]; exact h.noise
  · intro v; rw [hL]; exact h.kinetic v

end System

end Critical.Tangent.Cubic
