import PaperAlignment.KineticJointPoly
import PaperAlignment.KineticJointResolvent

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionContinuityUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}



theorem spectral_sub_le (b : Window) (hg : matrixCube G (1/8))
    (F H : C(RareHeatInterval,ℝ)) (x : UnitTorusL2) :
    ‖spectral b hg F x - spectral b hg H x‖ ≤ ‖F-H‖*‖x‖ := by
  let c (k : Grid 4) := ((F (point b hg k)-H (point b hg k):ℝ):ℂ)
  have he : ‖spectral b hg F - spectral b hg H‖ ≤ ‖F-H‖ := by
    refine rareTorusOperator_norm_le_of_repr _ c (norm_nonneg _) ?_ fun f k => ?_
    · intro k
      rw [show c k = ((F (point b hg k)-H (point b hg k):ℝ):ℂ) from rfl,Complex.norm_real]
      exact (F-H).norm_coe_le_norm _
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      spectral_repr,← sub_mul,c,Complex.ofReal_sub]
  exact ((spectral b hg F - spectral b hg H).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem joint_sub_le (b : Window) (hg : matrixCube G (1/8))
    (F H : C(RareHeatInterval,ℝ)) (x : Pair) :
    ‖joint b hg F x - joint b hg H x‖ ≤ ‖F-H‖*‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ((spectral_sub_le b hg F H x.1).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
    ((spectral_sub_le b cube_one F H x.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))

theorem track_bound {h : B.det ≠ 0} {w : ℕ → Window} {x : ℕ → Pair}
    (hx : Tracked h w x) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ‖x n‖ ≤ K := by
  obtain ⟨f,hf⟩ := hx 1 zero_lt_one
  refine ⟨1+‖f‖,by positivity,?_⟩
  filter_upwards [hf] with n hn
  linarith only [hn,put_le h w n f,(abs_le.mp (abs_norm_sub_norm_le (x n) (put h w n f))).2]

theorem continuous_profile {A : ℕ → KineticMatrix} (ha : ∀ n, matrixCube (A n) (1/8))
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (F : C(RareHeatInterval,ℝ)) : Preserves h w (fun n => joint (w n) (ha n) F) := by
  intro x hx
  obtain ⟨K,hK,hb⟩ := track_bound hx
  refine tracked_limit _ ?_
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 F (ε/K) (div_pos he hK)
  have hd : ‖F - poly p‖ ≤ ε/K := by rw [norm_sub_rev];exact hp.le
  refine ⟨_,joint_poly h w ha (preserve_coordinate h w ha hw hn) p x hx,?_⟩
  filter_upwards [hb] with n hb
  exact (joint_sub_le _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    ((le_div_iff₀ hK).mp hd))

end Transfer
end Critical.Modes.Anisotropic
