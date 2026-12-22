import PaperAlignment.KineticJointContinuous

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionTransferProfileUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}




variable {A : ℕ → KineticMatrix} (ha : ∀ n, matrixCube (A n) (1/8))
    (hw : Tendsto (fun n => (w n).L) atTop atTop) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))

include hw hn in
theorem moving {F : ℕ → C(RareHeatInterval,ℝ)} {Q : C(RareHeatInterval,ℝ)}
    (hf : Tendsto F atTop (𝓝 Q)) :
    Preserves h w (fun n => joint (w n) (ha n) (F n)) := by
  intro x hx
  obtain ⟨K,hK,hb⟩ := track_bound hx
  apply (continuous_profile h w ha hw hn Q x hx).close
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hd : Tendsto (fun n => ‖F n - Q‖ * K) atTop (𝓝 0) := by
    simpa using (hf.sub (tendsto_const_nhds (x := Q))).norm.mul_const K
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [hb] with n he
  exact (joint_sub_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

include hw hn in
theorem profile_limit {F : ℕ → C(RareHeatInterval,ℝ)} {Q : C(RareHeatInterval,ℝ)}
    (hf : Tendsto F atTop (𝓝 Q)) (f g : H)
    (hi : Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint f) -
      (w n).view.adjoint g) atTop (𝓝 0)) :
    Tendsto (fun n => spectral (w n) (ha n) (F n)
      ((w n).view.adjoint ((unitary h).symm f)) -
      (w n).view.adjoint ((unitary h).symm g)) atTop (𝓝 0) :=
  (moving h w ha hw hn hf _ (exact_track h w f)).identify hw g hi

end Transfer
end Critical.Modes.Anisotropic
