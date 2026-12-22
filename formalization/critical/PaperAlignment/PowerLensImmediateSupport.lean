import Critical.AnnulusBallFootprint
import Critical.AnnulusFreeCrudeCells

/-! Geometric support of every term in the terminal motion, in all
    Cameron–Martin channels, before the offset integral. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance ulLensImmediateSupport : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}
open Critical.Shield.Method.Vary.Gauge.Room Critical.Seed
variable {r : ℝ} (b : Seed.Cover r) (j : Fin b.n)

theorem immediate_project {u : Directions (n+1)} {y : UnitTorus}
    (hu : ∀ i, Supported (u i) (ball y R)) (hd : r+R ≤ dist (b.center j) y) :
    crudeCell b j u = 0 := by
  apply crudeCell_zero
  intro i
  filter_upwards [hu i] with z hz hmem
  apply hz
  intro h
  have he := mem_closedBall.mp hmem
  rw [dist_comm] at he
  exact (not_le_of_gt (add_lt_add_of_le_of_lt he (mem_ball.mp h)))
    (hd.trans (dist_triangle _ _ _))

theorem immediate_region {l : ℕ} {y : UnitTorus} (hR : 0 < R)
    (hd : r+R ≤ dist (b.center j) y) (u : RealTorusL2) :
    crudeCell b j (region n l y hR u) = 0 := by
  refine immediate_project b j ?_ hd
  intro i
  have ht := (tube n l y R).mem.mp (Window.include_mem (tube_open n l y hR) u) i
  by_cases hi : i.val ≤ l
  · simpa only [tube,if_pos hi] using ht
  have hh : Supported (region n l y hR u i) ∅ := by
    simpa only [tube,if_neg hi] using ht
  filter_upwards [hh] with z hz _
  exact hz (by simp)

theorem immediate_test {y : UnitTorus} (hd : r+R/2 ≤ dist (b.center j) y) :
    crudeCell b j (test n y R) = 0 := by
  refine immediate_project b j ?_ hd
  intro i
  rw [test,oneSlot_apply]
  split
  · exact cell_support _ measurableSet_ball (Subset.refl _)
  filter_upwards [Lp.coeFn_zero (μ:=(volume : Measure UnitTorus)) (E:=ℝ) (p:=2)] with z hz _
  exact hz

variable {level : Fin K → ℕ} {d : ℝ}
open scoped Classical

theorem immediate_far (h : Prepared m L A R) (n : ℕ) (t : UnitTorus)
    (ha : R+2*L+1 ≤ d/2)
    (p : Tag m L × Tag m L) (hp : p ∈ edges m L)
    (hw : r ≤ d/2/m p.1.1.1)
    (hf : d/m p.1.1.1 ≤ dist (b.center j) (place p.1 t)) :
    crudeCell b j (test n (place p.2 t) (m p.2.1.1:ℝ)⁻¹) = 0 ∧
    ∀ u, crudeCell b j (region n (level p.1.1.1) (place p.1 t)
      (div_pos h.width (h.positive p.1.1.1)) u) = 0 := by
  let x := b.center j
  have he : d/m p.1.1.1 ≤ dist x (place p.1 t) := hf
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive e.1
  have hu : dist (place (e,false) t) (place (e,true) t) ≤ 2*(L:ℝ)/m e.1 :=
    move_upper (by exact_mod_cast hm) (h.cells e.1) _ _
  have hw' : d/2/m e.1 + (m e.1:ℝ)⁻¹/2 + 2*(L:ℝ)/m e.1 ≤ d/m e.1 := by
    rw [show (m e.1:ℝ)⁻¹/2 = (1/2:ℝ)/m e.1 by ring,←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,h.width]) hm.le
  have hv : d/2/m e.1 + R/m e.1 ≤ d/m e.1 := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]) hm.le
  refine ⟨immediate_test b j ?_,fun u => immediate_region b j _ ?_ u⟩
  · have hh := dist_triangle_right x (place (e,false) t) (place (e,true) t)
    change d/m e.1 ≤ dist x (place (e,false) t) at he
    change r ≤ d/2/m e.1 at hw
    change r + (m e.1:ℝ)⁻¹/2 ≤ dist x (place (e,true) t)
    linarith only [he,hu,hw',hh,hw]
  exact (add_le_add_right hw _).trans (hv.trans he)

end Lattice
end Critical.Tangent.Cylindrical.Local
end
