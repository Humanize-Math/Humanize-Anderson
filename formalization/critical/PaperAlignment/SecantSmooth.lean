import PaperAlignment.SecantChord
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Critical.Trajectory.Body.Link.Chord
open Set Filter Topology Lifts FixedMass Modes
set_option maxHeartbeats 320000

variable {β D M L : ℝ} {p z : Body}

private theorem smooth_det (p z : Body) (t : ℝ) :
    ContDiffAt ℝ 1 (fun s => (G (0,0,mat p z s)).det) t := by
  have he (a b : Fin 4) : ContDiffAt ℝ 1 (fun s => G (0,0,mat p z s) a b) t := by
    simp only [G,Matrix.of_apply,mat,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact contDiffAt_const.add (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  simp_rw [Matrix.det_apply',Fin.prod_univ_four]
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))

def couplingAt (p z : Body) (t : ℝ) :=
  Real.sqrt (2*Real.pi^2 * root (mat p z t) / clockAt p z t)

private def inputs (p z : Body) (t : ℝ) : Body :=
  (couplingAt p z t, ((couplingAt p z t)^2)⁻¹, mat p z t)

theorem Ends.coupling_smooth (h : Ends β D L p z) (w : Window D M L)
    (hb : β ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ 1 (couplingAt p z) t ∧ 0 < couplingAt p z t := by
  have h₁ : 0 < clockAt p z t := lt_of_lt_of_le (by have := h.pos; positivity)
    (clock_range hb (h.pos) (h.time_close ht)).1
  have h₂ : 0 < root (mat p z t) := lt_trans (by norm_num)
    (w.close _ (h.matrix_close ht)).1
  have hd : 0 < (G (0,0,mat p z t)).det := Real.sqrt_pos.mp h₂
  have hy : ContDiffAt ℝ 1 (clockAt p z) t :=
    contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hu : 0 < 2*Real.pi^2 * root (mat p z t) / clockAt p z t := by positivity
  exact ⟨((contDiffAt_const.mul ((smooth_det p z t).sqrt hd.ne')).div hy h₁.ne').sqrt hu.ne',
    Real.sqrt_pos.mpr hu⟩

private theorem input_smooth (h : Ends β D L p z) (w : Window D M L)
    (hb : β ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ 1 (inputs p z) t := by
  obtain ⟨hc,hp⟩ := h.coupling_smooth w hb ht
  have hm : ContDiffAt ℝ 1 (mat p z) t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact hc.prodMk (((hc.pow 2).inv (pow_ne_zero _ hp.ne')).prodMk hm)

theorem Ends.joint_lip (h : Ends β D L p z) (w : Window D M L) (hb : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ c : ℝ,
      let a := atMass p z (t,c)
      let b := atMass p z (u,c)
      |a.2.1-b.2.1| ≤ C * |t-u| ∧ |(a.2.1^2)⁻¹-(b.2.1^2)⁻¹| ≤ C * |t-u| ∧
        ∀ k l, |G a k l - G b k l| ≤ C * |t-u| := by
  have hc : ContinuousOn (fderiv ℝ (inputs p z)) (Icc 0 1) := by
    intro t ht
    exact ((input_smooth h w hb ht).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max K 0,le_max_right _ _,fun t ht u hu c => ?_⟩
  intro a b
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun s hs => (input_smooth h w hb hs).differentiableAt le_rfl)
    (fun s hs => (hK s hs).trans (le_max_left _ 0)) hu ht
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs] at he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  refine ⟨h₁,h₃,fun k l => ?_⟩
  rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  exact (norm_le_pi_norm ((inputs p z t - inputs p z u).2.2) (index k l)).trans h₄

end Critical.Trajectory.Body.Link.Chord
