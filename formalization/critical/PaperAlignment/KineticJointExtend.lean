import PaperAlignment.KineticMovingProfile

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionContinuumUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


variable {F : ℕ → C(RareHeatInterval,ℝ)} {Q : C(RareHeatInterval,ℝ)}

theorem extend_profile (hf : Tendsto F atTop (𝓝 Q)) (P : Form.Op)
    (hi : ∀ k : RareWeakPDETest,
      Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint k.asLp) -
        (w n).view.adjoint (P k.asLp)) atTop (𝓝 0)) (f : H) :
    Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint f) -
      (w n).view.adjoint (P f)) atTop (𝓝 0) := by
  let D := ‖Q‖ + 1
  let K := D + ‖P‖
  have hd : 0 < D := by unfold D;positivity
  have hk : 0 < K := by unfold K;positivity
  have hD : ∀ᶠ n in atTop, ‖F n‖ < D :=
    hf.norm.eventually (gt_mem_nhds (show ‖Q‖ < D by unfold D;linarith))
  let A (n : ℕ) := ((spectral (w n) cube_one (F n)).restrictScalars ℝ).comp
    (w n).view.adjoint - (w n).view.adjoint.comp P
  have hA (n : ℕ) (hn : ‖F n‖ < D) (u : H) : ‖A n u‖ ≤ K*‖u‖ := by
    have he : ‖spectral (w n) cube_one (F n)‖ ≤ ‖F n‖ := torusFourierMultiplier_norm_le _ _ _
    have hu := ((spectral (w n) cube_one (F n)).le_opNorm ((w n).view.adjoint u)).trans
      (mul_le_mul (he.trans hn.le) ((w n).lift_norm u) (norm_nonneg _) hd.le)
    have hv := ((w n).lift_norm (P u)).trans (P.le_opNorm _)
    rw [show K = D + ‖P‖ by rfl,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu hv)
  change Tendsto (fun n => A n f) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨k,hk'⟩ := Metric.denseRange_iff.mp denseRange_rareWeakPDETest_asLp f
    ((ε/2)/K) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀' hk] at hk'
  filter_upwards [hD,Metric.tendsto_nhds.mp (hi k) _ (half_pos he)] with n hn hm
  refine (dist_triangle _ (A n k.asLp) _).trans_lt ((add_lt_add ?_ hm).trans_eq (add_halves ε))
  rw [dist_eq_norm,← map_sub]
  exact (hA n hn _).trans_lt hk'

end Transfer
end Critical.Modes.Anisotropic
