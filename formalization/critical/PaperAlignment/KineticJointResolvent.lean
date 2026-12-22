import PaperAlignment.KineticResolventTest
import PaperAlignment.KineticJointLimit

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionResolventChartUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)




variable {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))

theorem resolve_core {A : KineticMatrix}
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (hn : Tendsto G atTop (𝓝 A))
    (u : RareWeakPDETest) (c : ℝ) :
    Tendsto (fun n =>
      spectral (w n) (hg n) coordinate ((w n).view.adjoint (c • (u.asLp + image A u))) -
        (w n).view.adjoint (c • u.asLp)) atTop (𝓝 0) := by
  let v n := c • massiveTest (w n) (G n) u
  let f := c • (u.asLp + image A u)
  have he : Tendsto (fun n => ‖f - v n‖) atTop (𝓝 0) := by
    have hv : Tendsto v atTop (𝓝 f) := (massive_limit w hw hn u).const_smul c
    simpa using (tendsto_const_nhds (x := f) |>.sub hv).norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hw u] with n hu
  have he' : spectral (w n) (hg n) coordinate ((w n).view.adjoint (v n)) =
      (w n).view.adjoint (c • u.asLp) := by
    unfold v
    rw [map_smul (w n).view.adjoint,map_smul (w n).view.adjoint,show c • (w n).view.adjoint (massiveTest (w n) (G n) u) =
      (c:ℂ) • (w n).view.adjoint (massiveTest (w n) (G n) u) by rfl,
      map_smul,resolvent_test _ _ _ hu]
    rfl
  rw [← he',← map_sub,← map_sub]
  exact (resolvent_bound _ _ _).trans ((w n).lift_norm _)

theorem preserve_coordinate
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (hn : Tendsto G atTop (𝓝 (Bᵀ*B))) :
    Preserves h w (fun n => joint (w n) (hg n) coordinate) := by
  apply preserve_of_core h w _ (fun n z => joint_bound _ _ _)
  intro u
  refine (exact_track h w u.asLp).close ?_
  have h₁ := resolve_core w hg hw hn (testBack h u) (jac B)⁻¹
  have h₂ := resolve_core w (G := fun _ => 1) (fun _ => cube_one)
    hw tendsto_const_nhds u 1
  rw [← unitary_source,← unitary_back] at h₁
  rw [identity_image,one_smul,one_smul] at h₂
  exact h₁.prodMk_nhds h₂

end Transfer
end Critical.Modes.Anisotropic
