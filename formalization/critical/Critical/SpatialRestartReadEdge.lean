import Critical.SpatialRestartReadNoise
import Critical.TangentSlotEdge

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance restartReadEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

open Metric Channel Even.Pieces
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]
  {n : ℕ}

namespace Lattice
variable {K L : ℕ} {A R ρ r : ℝ} {m : Fin K → ℕ} {x : UnitTorus}

open scoped Classical

theorem saved_edge {ℓ : ℕ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
    (hq : SharedPrefix W ℓ (closedBall x ρ) μ) (h : Prepared m L A R)
    {a : Fin (n+1) → Channel} (v : Raw.Readings a UnitTorus (Tag m L) A)
    (level : Fin K → ℕ) (hl : ∀ u, level u ≤ ℓ) (den : Fin K → ℝ)
    (hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|)
    (t : UnitTorus) (p : Tag m L × Tag m L) (hp : p ∈ edges m L)
    (ha : R+2*L+1 ≤ r) (ht : dist x (place p.1 t) + r/m p.1.1.1 ≤ ρ) :
    let V := v.motion W ((h.pairs level den hd).stencil n)
    ∀ᵐ z ∂μ, V.term t p z.1 = V.term t p z.2 := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive e.1
  have hu : dist (place (e,false) t) (place (e,true) t) ≤ 2*(L:ℝ)/m e.1 :=
    move_upper (by exact_mod_cast hm) (h.cells e.1) _ _
  change dist x (place (e,false) t) + r/m e.1 ≤ ρ at ht
  apply Raw.Readings.saved_term hq
  · intro u
    refine ⟨?_,fun a ha => ?_⟩
    · refine Raw.region_slot (x := place (e,false) t) _ (div_pos h.width hm) ?_ _
      intro y hy
      have hh := Metric.mem_ball.mp hy
      change dist y (place (e,false) t) < R/m e.1 at hh
      have he := hh.le.trans (div_le_div_of_nonneg_right
        (show R ≤ r by linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]) hm.le)
      exact Metric.mem_closedBall.mpr (by linarith only [he,ht,dist_triangle_right y x (place (e,false) t)])
    have he := Local.region_later n (level e.1) (place (e,false) t) (div_pos h.width hm)
      ((hl e.1).trans_lt ha) u
    rw [coord_apply] at he
    exact he
  refine ⟨?_,fun a ha => ?_⟩
  swap
  · have he := Local.test_later n (place (e,true) t) (m e.1:ℝ)⁻¹ ((Nat.zero_le _).trans_lt ha)
    rw [coord_apply] at he
    exact he
  refine Raw.test_slot (x := place (e,true) t) (S := (m e.1:ℝ)⁻¹) ?_
  intro y hy
  have hh := Metric.mem_ball.mp hy
  change dist y (place (e,true) t) < (m e.1:ℝ)⁻¹/2 at hh
  have hv : (m e.1:ℝ)⁻¹/2 + 2*(L:ℝ)/m e.1 ≤ r/m e.1 := by
    rw [show (m e.1:ℝ)⁻¹/2 = (1/2:ℝ)/m e.1 by ring,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,h.width]) hm.le
  apply Metric.mem_closedBall.mpr
  linarith only [ht,hh,hu,hv,dist_triangle_right y x (place (e,false) t),
    dist_triangle_right y (place (e,false) t) (place (e,true) t)]

end Lattice
end Critical.Tangent.Cylindrical.Local
