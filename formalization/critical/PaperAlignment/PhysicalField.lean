import PaperAlignment.PhysicalRay
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A global smooth velocity in (L,c,q,G,G_a). A smooth cutoff below the
compact working range removes the square-root singularity at zero. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology Lifts
open scoped ContDiff
set_option maxHeartbeats 630000

def toPaper (p : StripPoint) : StripPoint :=
  (-p.1, (p.2.1.1, p.2.1.2.1^2, p.2.1.2.2), p.2.2)

def fromPaper (p : StripPoint) : StripPoint :=
  (-p.1, (p.2.1.1, Real.sqrt p.2.1.2.1, p.2.1.2.2), p.2.2)

theorem fromPaper_toPaper {p : StripPoint} (h : 0 < p.2.1.2.1) :
    fromPaper (toPaper p) = p := by simp [toPaper,fromPaper,Real.sqrt_sq h.le]

theorem toPaper_fromPaper {p : StripPoint} (h : 0 < p.2.1.2.1) :
    toPaper (fromPaper p) = p := by simp [toPaper,fromPaper,Real.sq_sqrt h.le]

theorem fromPaper_smooth {x : StripPoint} (hx : 0 < x.2.1.2.1) :
    ContDiffAt ℝ ∞ fromPaper x := by
  have h : ContDiffAt ℝ ∞ (fun z : StripPoint => z) x := contDiffAt_id
  exact h.fst.neg.prodMk ((h.snd.fst.fst.prodMk
    ((h.snd.fst.snd.fst.sqrt hx.ne').prodMk h.snd.fst.snd.snd)).prodMk h.snd.snd)

namespace StripField
variable {v : StripField Body} {δ : ℝ} {x : StripPoint}

def paper (v : StripField Body) (δ : ℝ) (x : StripPoint) : Body :=
  Real.smoothTransition (x.2.1.2.1/δ-1) •
    physicalSpeed (Real.sqrt x.2.1.2.1) (v.joint (fromPaper x))

theorem paper_zero (hd : 0 < δ) (hx : x.2.1.2.1 ≤ δ) : v.paper δ x = 0 := by
  rw [paper,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hd).mpr hx)),zero_smul]

theorem paper_eq (hd : 0 < δ) (hx : 2*δ ≤ x.2.1.2.1) :
    v.paper δ x = physicalSpeed (Real.sqrt x.2.1.2.1) (v.joint (fromPaper x)) := by
  have he : 2 ≤ x.2.1.2.1/δ := (le_div_iff₀ hd).mpr hx
  rw [paper,Real.smoothTransition.one_of_one_le (by linarith only [he]),one_smul]

theorem paper_smooth (hv : v.Smooth) (hd : 0 < δ) : ContDiff ℝ ∞ (v.paper δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x.2.1.2.1
  · have hq : ContDiffAt ℝ ∞ (fun z : StripPoint => z.2.1.2.1) x :=
      (show ContDiffAt ℝ ∞ (fun z : StripPoint => z) x from contDiffAt_id).snd.fst.snd.fst
    have hg := hq.sqrt hx.ne'
    have hm := fromPaper_smooth hx
    have he := hv.1.contDiffAt.comp x hm
    have hf : ContDiffAt ℝ ∞ (fun z : StripPoint =>
        Real.smoothTransition (z.2.1.2.1/δ-1)) x :=
      Real.smoothTransition.contDiffAt.comp x ((hq.div_const δ).sub contDiffAt_const)
    apply hf.smul
    unfold physicalSpeed
    exact he.fst.neg.prodMk (((contDiffAt_const.mul hg).mul he.snd.fst).prodMk he.snd.snd.neg)
  have hc : ContinuousAt (fun z : StripPoint => z.2.1.2.1) x := by fun_prop
  refine (contDiffAt_const (c := (0:Body))).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (gt_mem_nhds ((le_of_not_gt hx).trans_lt hd))] with z hz
  exact paper_zero hd hz.le

theorem paper_support (hv : v.Smooth) (hd : 0 < δ) : HasCompactSupport (v.paper δ) := by
  have h : Continuous toPaper := by unfold toPaper; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hv.2.image h)
  intro x hx
  have hp : δ < x.2.1.2.1 := lt_of_not_ge (fun he => hx (paper_zero hd he))
  refine ⟨fromPaper x,subset_closure ?_,toPaper_fromPaper (hd.trans hp)⟩
  intro hz
  apply hx
  change v.joint (fromPaper x) = 0 at hz
  simp [paper,hz,physicalSpeed]

theorem paper_bound {V : ℝ} (h : ∀ z, ‖Body.kinetic (v.joint z)‖ ≤ V) (x : StripPoint) :
    ‖Body.kinetic (v.paper δ x)‖ ≤ V := by
  rw [paper,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
  change ‖-(v.joint (fromPaper x)).2.2‖ ≤ V
  rw [norm_neg]
  exact h _

end StripField
end Critical.Trajectory
