import Critical.AnnulusBallPacking
import Critical.AnnulusAtlasSilent

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularBallFootprintFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

private theorem lifted_far (d : Channel) {x y : UnitTorus} {R : ℝ} {a : RealTorusL2}
    (hu : Supported a (ball y R)) (hd : d.ε*d.φ.radius + R ≤ dist x y) :
    (d.lift a).val x = 0 := by
  have ht := d.φ.test_zero_outside_enlargedBall d.pos x 0 (mem_closedBall_self (x:=x) le_rfl)
  rw [zero_add] at ht
  change ⟪a,d.φ.test d.pos x⟫_ℝ = 0
  apply separate hu ht
  refine disjoint_left.mpr fun z hz hy => ?_
  have h₁ := mem_closedBall.mp hy
  rw [dist_comm] at h₁
  linarith only [hd,h₁,mem_ball.mp hz,dist_triangle x z y]

theorem region_far (d : Channel) {l i : ℕ} {R : ℝ} {x y : UnitTorus} (hR : 0 < R)
    (hd : i ≤ l → d.ε*d.φ.radius + R ≤ dist x y) (u : RealTorusL2) :
    (d.lift (coord (n+1) i (region n l y hR u))).val x = 0 := by
  by_cases hi : l < i
  · rw [region_later n l _ hR hi, map_zero]
    rfl
  by_cases hn : i < n+1
  · let j : Fin (n+1) := ⟨i,hn⟩
    have hi' := le_of_not_gt hi
    apply lifted_far d _ (hd hi')
    change Supported (coord (n+1) j.val _) _
    rw [coord_apply]
    have ht := (tube (n) l y R).mem.mp (Window.include_mem (tube_open n l y hR) u) j
    simpa only [tube,j,if_pos hi'] using ht
  rw [coord,dif_neg hn]
  change (d.lift 0).val x = 0
  rw [map_zero]
  rfl

theorem test_far (d : Channel) {i : ℕ} {r : ℝ} {x y : UnitTorus}
    (hd : i = 0 → d.ε*d.φ.radius + r/2 ≤ dist x y) :
    (d.lift (coord (n+1) i (test n y r))).val x = 0 := by
  by_cases hi : i = 0
  · subst i
    apply lifted_far d _ (hd rfl)
    change Supported (coord (n+1) (0:Fin (n+1)).val _) _
    rw [coord_apply,test,oneSlot_apply,if_pos rfl]
    exact cell_support _ measurableSet_ball (Subset.refl _)
  rw [test_later n y r (Nat.pos_of_ne_zero hi),map_zero]
  rfl

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ} {level : Fin K → ℕ} {r : ℝ}

open scoped Classical

theorem far (h : Prepared m L A R) (n i : ℕ) (d : Channel) (x t : UnitTorus)
    (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ j, i ≤ level j → d.ε*d.φ.radius ≤ r/2/m j)
    (p : Tag m L × Tag m L) (hp : p ∈ edges m L) (hf : p ∉ hits m L x t r) :
    (d.lift (coord (n+1) i (test n (place p.2 t) (m p.2.1.1:ℝ)⁻¹))).val x = 0 ∧
    ∀ u, (d.lift (coord (n+1) i (region n (level p.1.1.1) (place p.1 t)
      (div_pos h.width (h.positive p.1.1.1)) u))).val x = 0 := by
  have he : r/m p.1.1.1 ≤ dist x (place p.1 t) :=
    le_of_not_gt fun hu => hf (Finset.mem_filter.mpr ⟨hp,hu⟩)
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive e.1
  have hu : dist (place (e,false) t) (place (e,true) t) ≤ 2*(L:ℝ)/m e.1 :=
    move_upper (by exact_mod_cast hm) (h.cells e.1) _ _
  have hw' : r/2/m e.1 + (m e.1:ℝ)⁻¹/2 + 2*(L:ℝ)/m e.1 ≤ r/m e.1 := by
    rw [show (m e.1:ℝ)⁻¹/2 = (1/2:ℝ)/m e.1 by ring,←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,h.width]) hm.le
  have hv : r/2/m e.1 + R/m e.1 ≤ r/m e.1 := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]) hm.le
  refine ⟨test_far d (fun hi => ?_), fun u => region_far d _ (fun hi => ?_) u⟩
  · have hh := dist_triangle_right x (place (e,false) t) (place (e,true) t)
    have h₁ := hw e.1 (hi ▸ Nat.zero_le _)
    change r/m e.1 ≤ dist x (place (e,false) t) at he
    change d.ε*d.φ.radius + (m e.1:ℝ)⁻¹/2 ≤ dist x (place (e,true) t)
    linarith only [he,hu,hw',hh,h₁]
  exact (add_le_add_right (hw e.1 hi) _).trans (hv.trans he)

end Lattice
end Critical.Tangent.Cylindrical.Local

