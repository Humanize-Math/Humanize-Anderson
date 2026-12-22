import Critical.TransitArcTriangle
import Critical.TransitArcPairedModes

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D Trajectory
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N D ε : ℝ} {V W : Grid 4 → Ω → ℝ} {x y : Fast}

structure RawBand (D : ℝ) (x : Fast) : Prop where
  lower : 2/D ≤ x.1
  upper : x.1 ≤ D/2
  small : ‖x.2‖ ≤ radius/2

theorem RawBand.box_mem (h : RawBand D x) (hd : 0 < D) : x ∈ box D := by
  refine ⟨⟨(div_le_div_of_nonneg_right (by norm_num) hd.le).trans h.lower,
    h.upper.trans (half_le_self hd.le)⟩,Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  exact h.small.trans (half_le_self radius_pos.le)

theorem RawBand.near (h : RawBand D x) (h₁ : ε < 1/D)
    (h₂ : ε < D/2) (h₃ : ε < radius/2) (he : dist y x ≤ ε) :
    y ∈ interior (box D) := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq] at he
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hi : y ∈ Ioo (1/D) D ×ˢ Metric.ball (0:Kinetic) radius := by
    refine ⟨⟨?_,?_⟩,Metric.mem_ball.mpr ?_⟩
    · have hq : 2/D = 1/D + 1/D := by ring
      linarith only [h.lower,hq,h₁,(abs_le.mp he.1).1]
    · linarith only [h.upper,h₂,(abs_le.mp he.1).2]
    have hm := dist_triangle y.2 x.2 0
    rw [dist_zero_right x.2] at hm
    linarith only [hm,he.2,h.small,h₃]
  exact Filter.mem_of_superset ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hi)
    (fun z hz => ⟨Ioo_subset_Icc_self hz.1,Metric.ball_subset_closedBall hz.2⟩)

structure WithinBand (D ε : ℝ) : Prop where
  pos : 0 < D
  lower : ε < 1/D
  upper : ε < D/2
  small : ε < radius/2

theorem LowChange.interior_band (h : LowChange μ N V W ε) (hn : 0 < N)
    (he : WithinBand D ε) (hr : RawBand D (raw μ N 0 W)) :
    raw μ N 0 V ∈ interior (box D) :=
  hr.near he.lower he.upper he.small (h.dist_raw hn)

end Critical.LinearFlow.Meter
