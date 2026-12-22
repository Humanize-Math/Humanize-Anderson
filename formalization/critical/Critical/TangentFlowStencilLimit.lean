import Critical.TangentFlowStencil


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowStencilLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

namespace Stencil

theorem finite {u : Finset I} {V : I → F} {c : I → ℝ} (hs : 0 ≤ s)
    (h : ∀ l ∈ u, Stencil s (c l) (V l)) :
    Stencil s (∑ l ∈ u, c l) (∑ l ∈ u, V l) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h₀ : Stencil s 0 (0:F) := by
      refine ⟨le_rfl,by simp,by simp,?_⟩
      intro ds _ k
      have hh : iter ds (0:F) = 0 := by simpa using iter_scale ds 0 (0:F)
      simp [hh]
    exact h₀
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl)) hs

theorem pointwise {α : Type*} {p : Filter α} {Y : α → F}
    (h : ∀ k, Tendsto (fun u => Y u k) p (𝓝 (f k))) (ds : List I) (k : I) :
    Tendsto (fun u => iter ds (Y u) k) p (𝓝 (iter ds f k)) := by
  induction ds generalizing f Y with
  | nil => exact h k
  | cons d ds ih =>
    exact ih (Y:=fun u => diff d (Y u)) (f:=diff d f)
      (fun l => (h (l+d)).sub (h l))

theorem closed {α : Type*} {p : Filter α} [NeBot p] {Y : α → F}
    (h : ∀ k, Tendsto (fun u => Y u k) p (𝓝 (f k)))
    (hx : ∀ u, Stencil s D (Y u)) : Stencil s D f := by
  refine ⟨(hx (Filter.Eventually.exists (Filter.Eventually.of_forall (f:=p) fun _ => trivial)).choose).positive,
    le_of_tendsto' ((h 0).abs.const_mul s) (fun u => (hx u).value),?_,?_⟩
  · intro k hk
    exact le_of_tendsto' ((((h 0).const_mul 2).sub (h k)).sub (h (-k))).abs
      fun u => (hx u).second k hk
  intro ds hd k
  exact le_of_tendsto' (pointwise h ds k).abs fun u => (hx u).fourth ds hd k

end Stencil

end Critical.Tangent.Cubic
