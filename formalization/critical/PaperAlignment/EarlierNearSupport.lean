import Critical.TangentSlotNear
import PaperAlignment.EarlierNearProjection

/-! A lattice edge cannot contribute to a direction cell outside its support. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Set Filter Metric
open Critical.Tangent.Cylindrical Channel Local Local.Lattice
open Critical.Seed Critical.Shield.Alarm.Mass
open scoped NNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
open scoped Classical

variable {n K L : ℕ} {r ρ A R δ : ℝ} (b : Seed.Cover r) (j : Fin b.n)
local notation "μ" => (volume : Measure UnitTorus)

private theorem earlier_misses (u : Directions n) {x : UnitTorus}
    (hu : ∀ i, Supported (u i) (ball x ρ)) (hd : r+ρ ≤ dist (b.center j) x) :
    crudeCell b j u = 0 := by
  apply crudeCell_zero
  intro i
  filter_upwards [hu i] with y hy hm
  apply hy
  intro he
  have hh := dist_triangle_left (b.center j) x y
  linarith only [hh,hd,mem_closedBall.mp hm,mem_ball.mp he]

variable {m : Fin K → ℕ} {level : Fin K → ℕ}

theorem earlier_far_cell (h : Prepared m L A R) (n : ℕ) (t : UnitTorus)
    (ha : R+2*L+1 ≤ δ)
    (p : Tag m L × Tag m L) (hp : p ∈ edges m L)
    (hf : r+δ/m p.1.1.1 ≤ dist (b.center j) (place p.1 t)) :
    crudeCell b j (Tangent.Cylindrical.Local.test n (place p.2 t) (m p.2.1.1:ℝ)⁻¹) = 0 ∧
    ∀ u, crudeCell b j (Tangent.Cylindrical.Local.region n (level p.1.1.1) (place p.1 t)
      (div_pos h.width (h.positive p.1.1.1)) u) = 0 := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive e.1
  have hu : dist (place (e,false) t) (place (e,true) t) ≤ 2*(L:ℝ)/m e.1 :=
    move_upper (by exact_mod_cast hm) (h.cells e.1) _ _
  have hw : (m e.1:ℝ)⁻¹/2 + 2*(L:ℝ)/m e.1 ≤ δ/m e.1 := by
    rw [show (m e.1:ℝ)⁻¹/2 = (1/2:ℝ)/m e.1 by ring,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,h.width]) hm.le
  change r+δ/m e.1 ≤ dist (b.center j) (place (e,false) t) at hf
  constructor
  · apply earlier_misses b j (x := place (e,true) t) (ρ := (m e.1:ℝ)⁻¹/2)
    · intro l
      rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
      split
      · exact cell_support _ _ (Subset.refl _)
      filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[μ] 0 from Lp.coeFn_zero ℝ 2 _] with z hz
      exact fun _ => hz
    linarith only [hf,hw,hu,dist_triangle_right (b.center j) (place (e,false) t) (place (e,true) t)]
  intro u
  apply earlier_misses b j (x := place (e,false) t) (ρ := R/m e.1)
  · intro l
    have hh := (tube n (level e.1) (place (e,false) t) (R/m e.1)).mem.mp
      (Window.include_mem (tube_open n _ _ (div_pos h.width hm)) u) l
    filter_upwards [hh] with z hz he
    apply hz
    simp only [tube]
    split
    · exact he
    simp
  exact (add_le_add_left (div_le_div_of_nonneg_right
    (show R ≤ δ by linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]) hm.le) r).trans hf

end Critical.Shield.Method.Vary.Gauge.Room