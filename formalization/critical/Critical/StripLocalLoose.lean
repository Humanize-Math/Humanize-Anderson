import Critical.StripFresh
import Critical.StripLoose

/-! A physical point having the improved margins has a neighborhood
on its time arc where all closed parameter inequalities hold. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open Filter Set Trajectory.Body
open scoped Topology
set_option maxHeartbeats 320000

local notation "State" => Trajectory.Body
variable {β J N M : ℝ} {x : State} {f : ℝ → State} {D : Set ℝ}


variable {t : ℝ}

private theorem sub_lt {g h : ℝ → ℝ} (hg : ContinuousWithinAt g D t)
    (hh : ContinuousWithinAt h D t) (he : g t < h t) : ∀ᶠ u in 𝓝[D] t, g u ≤ h u := by
  have he' := (hg.sub hh).tendsto.eventually (gt_mem_nhds (sub_neg.mpr he))
  exact he'.mono (fun u hu => (sub_neg.mp hu).le)

theorem local_loose (hf : ContinuousWithinAt f D t) (hp : 256 ≤ -t)
    (hJ : 0 < J) (hn : 64*J < -t) (h : Trajectory.Body.Safe β J (-t) (f t))
    (hs : Trajectory.Body.Strict β (-t) (f t))
    (hc : (f t).2.1 * Real.sqrt (-t) ∈ Ioo Real.pi (2*Real.pi)) :
    ∀ᶠ u in 𝓝[D] t, Loose β J (-u) (f u) := by
  have hpos : 0 < -t := by linarith
  have hm : ContinuousWithinAt (fun u => -u) D t := continuousWithinAt_id.neg
  have h₀ := (hf.snd.fst.mul hm.sqrt).tendsto.eventually (Ioo_mem_nhds hc.1 hc.2)
  have he := mass_open hJ hn hpos h
  have h₁ := sub_lt hf.fst.abs
    ((show ContinuousWithinAt (fun _ : ℝ => (2:ℝ)) D t from continuousWithinAt_const).mul
      (((show ContinuousWithinAt (fun _ : ℝ => (2:ℝ)) D t from continuousWithinAt_const).mul hm).rexp)) he
  have hv := (kinetic.continuous.continuousAt.comp_continuousWithinAt hf).norm
  have hu : 1/Real.sqrt (-t) < 1/8 :=
    one_div_lt_one_div_of_lt (by norm_num) (Real.lt_sqrt_of_sq_lt (by linarith only [hp]))
  have h₂ := hv.tendsto.eventually (gt_mem_nhds (hs.small.trans hu))
  have h₃ := sub_lt (hf.fst.sub (show ContinuousWithinAt (fun _ : ℝ => (1:ℝ)) D t from continuousWithinAt_const)).abs
    (((show ContinuousWithinAt (fun _ : ℝ => J) D t from continuousWithinAt_const).mul (hf.snd.fst.pow 2)).div
      (hm.neg.rexp.pow 2) (pow_ne_zero 2 (Real.exp_pos _).ne')) h.bound
  have hg : (f t).2.1 ≠ 0 := by
    intro hg
    have hh := hc.1
    rw [hg,zero_mul] at hh
    exact (not_lt.mpr Real.pi_pos.le) hh
  have hG : Continuous G := continuous_matrix (fun i j => continuous_G i j)
  have hdet := hG.matrix_det.sqrt.continuousAt.comp_continuousWithinAt hf
  have hq := (show ContinuousWithinAt (fun _ : ℝ => 2*Real.pi^2) D t from continuousWithinAt_const).div (hf.snd.fst.pow 2)
    (pow_ne_zero 2 hg)
  have hz : ContinuousWithinAt (fun u => |Trajectory.Body.clock (f u)/(-u)-1|) D t :=
    ((((hq.mul hdet).div hm hpos.ne').sub continuousWithinAt_const)).abs
  have h₄ := hz.tendsto.eventually (gt_mem_nhds hs.clock)
  have h₅ := sub_lt hv ((show ContinuousWithinAt (fun _ : ℝ => (1:ℝ)) D t from continuousWithinAt_const).div hm.sqrt
    (Real.sqrt_pos.mpr hpos).ne') hs.small
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅] with u hu ha hb hc hd he
  exact ⟨⟨⟨hu.1.le,hu.2.le⟩,ha,hb.le⟩,hc,hd.le,he⟩

end Critical.Shield.Method.Vary
