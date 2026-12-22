import PaperAlignment.VaryCrossStep
import Critical.SeedNear

/-!
Physical clock and matrix controls for a single record array. For the
canonical path these follow from propagation up to the actual (possibly
partial) terminal strip.
-/

noncomputable section
namespace Critical.Trajectory.Chart
open Modes Filter Topology
set_option maxHeartbeats 480000

theorem coordinates_cube {z : Record.Box} {B : ℝ} (h : matrixCube z.matrix B) :
    ‖z.coordinates‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonempty]
  intro k
  let a := (Fintype.equivFinOfCardEq
    (by decide : Fintype.card Record.Upper = 10)).symm k
  have he : (⟨(min a.1.1 a.1.2,max a.1.1 a.1.2),min_le_max⟩ : Record.Upper) = a := by
    apply Subtype.ext
    exact Prod.ext (min_eq_left a.property) (max_eq_right a.property)
  have hh := h a.1.1 a.1.2
  rw [Record.Box.matrix,Matrix.of_apply,add_sub_cancel_left] at hh
  change |(z.2.2.2 (⟨(min a.1.1 a.1.2,max a.1.1 a.1.2),min_le_max⟩ : Record.Upper) : ℝ)| ≤ B at hh
  rw [he] at hh
  rw [Real.norm_eq_abs]
  exact hh

def CrossTrace (u : ℝ) (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∃ (e : ℕ → ℝ) (A δ : ℝ), Tendsto e atTop (𝓝 0) ∧ 0 < A ∧ 0 < δ ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      Scheme.ClockWindow u A δ (e n) j (Record.Box.clock j (Z n j)) ∧
      ‖(Z n j).coordinates‖ ≤ A / scale j

theorem SinglePath.cross_trace {q : Chart} {u : ℝ} (h : q.SinglePath u)
    {i : ℕ → Cutoff} (hi : Tendsto i atTop (Cutoff.approach u)) (a : ℝ) :
    CrossTrace u (fun n => q.record (i n) ((q.plan (i n)).base+(i n).width*a)) := by
  obtain ⟨C,δ,hC,hδ,hr⟩ := h.uniform (show 0 < |a|+1 by positivity)
  let η := min δ (1/2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  let B := max C (C/(1-2^(-η)) + (3+|u|))
  have hCB : C ≤ B := le_max_left _ _
  have he := (Cutoff.tendsto_iff.mp hi).2
  have ht := Paths.terminal_range (Cutoff.length_tendsto.comp hi) he
  have hl : Tendsto (fun n => (i n).last) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    have hlen := Cutoff.length_tendsto.comp hi
    filter_upwards [hlen.eventually (eventually_ge_atTop 1),
      hlen.eventually (eventually_gt_atTop (2*scale j))] with n hn hn'
    by_contra! hsmall
    change 2*scale j < (i n).length at hn'
    linarith only [((i n).dyadic hn).2,hn',scale_mono hsmall.le]
  refine ⟨_,B,η,he,hC.trans_le hCB,hη,?_⟩
  filter_upwards [hr,scale_tendsto.eventually (eventually_ge_atTop (16:ℝ))] with j hj h₀
  filter_upwards [ht,hi.eventually hj,hl.eventually (eventually_gt_atTop j)] with n hn hs hk
  have hp := hs a (by linarith) C η le_rfl (min_le_left _ _)
  have hclock := (Leg.of_entries hk h₀ hp.1 hp.2).trace.clock
  exact ⟨hclock.window hn hC hη (min_le_right _ _) (le_max_right _ _),
    (coordinates_cube (hp.matrix_bound hC le_rfl hk)).trans
      (div_le_div_of_nonneg_right hCB (scale_pos j).le)⟩

end Critical.Trajectory.Chart
