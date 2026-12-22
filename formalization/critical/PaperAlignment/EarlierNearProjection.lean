import Critical.AnnulusFreeCrudeCells
import Critical.AnnulusFreeAperturePrice

/-! Partitioning a large observation cell into a square sum at the motion radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Set Filter Metric
open Critical.Tangent.Cylindrical Channel Local
open Critical.Seed Critical.Shield.Alarm.Mass
open scoped NNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {n : ℕ} {r κ : ℝ} (b : Seed.Cover r) (j : Fin b.n)
local notation "μ" => (volume : Measure UnitTorus)


open Critical.Tangent.FreeSum

theorem motion_partition (u : Directions n) :
    ‖u‖^2 = ∑ i, ‖crudeCell b i u‖^2 := by
  have he (i : Fin b.n) : ⟪crudeCell b i u,u⟫_ℝ = ‖crudeCell b i u‖^2 := by
    let W : Window n := ⟨fun _ => b.label ⁻¹' {i},fun _ => b.meas (measurableSet_singleton _)⟩
    have hh := W.orthogonal u ⟨W.restrict u,W.inside u⟩
    change ⟪crudeCell b i u,u-crudeCell b i u⟫_ℝ = 0 at hh
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at hh
    exact sub_eq_zero.mp hh
  simp_rw [←he]
  rw [← sum_inner,crudeCell_sum,real_inner_self_eq_norm_sq]

variable {t : ℝ}

theorem motion_on_ball (u : Directions n) (hr : r ≤ t) :
    crudeCell b j (beams n (b.center j) t u) = crudeCell b j u := by
  let W := shutter n (b.center j) t
  have he : beams n (b.center j) t u = W.restrict u := by
    change (W.space.orthogonalProjection u : Directions n) = _
    apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (W.inside u)
    exact fun v hv => W.orthogonal u ⟨v,hv⟩
  rw [he,eq_comm,← sub_eq_zero,←map_sub]
  apply crudeCell_zero
  intro i
  filter_upwards [W.outside u i] with y hy hm
  exact hy (fun hn => hn (Metric.closedBall_subset_closedBall hr hm))

theorem motion_intersection (u : Directions n) (a : Cover t) (i : Fin a.n) :
    ‖crudeCell b j (crudeCell a i u)‖ ≤ ‖beams n (b.center j) r u‖ := by
  have he : crudeCell b j (crudeCell a i u) = crudeCell a i (crudeCell b j u) := by
    apply PiLp.ext
    intro k
    apply Lp.ext
    filter_upwards [crudeCell_ae b j (crudeCell a i u) k,crudeCell_ae a i (crudeCell b j u) k,
      crudeCell_ae a i u k,crudeCell_ae b j u k] with y hy hh ha hb
    by_cases h : y ∈ b.label ⁻¹' {j} <;>
      by_cases h' : y ∈ a.label ⁻¹' {i} <;> simp [hy,hh,ha,hb,h,h']
  rw [he,← motion_on_ball b j u le_rfl]
  exact (crudeCell_norm _ _ _).trans (crudeCell_norm _ _ _)

theorem motion_empty (u : Directions n) (a : Cover t) (i : Fin a.n)
    (h : r+t < dist (a.center i) (b.center j)) :
    crudeCell b j (crudeCell a i u) = 0 := by
  apply crudeCell_zero
  intro k
  filter_upwards [crudeCell_supported a i u k] with y hy hm
  apply hy
  intro he
  have hh := dist_triangle_left (a.center i) (b.center j) y
  linarith only [hh,h,Metric.mem_closedBall.mp hm,Metric.mem_closedBall.mp he]

end Critical.Shield.Method.Vary.Gauge.Room