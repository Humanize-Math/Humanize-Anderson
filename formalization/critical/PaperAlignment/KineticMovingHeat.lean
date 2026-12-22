import PaperAlignment.KineticHeatSpectral

/-! Transfer the heat multiplier in the moving domain. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingHeatLimitUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


variable {s : ℕ → ℝ} {σ : ℝ} {A : ℕ → KineticMatrix}


theorem scale_lift {u : ℕ → UnitTorusL2} {c : ℕ → ℝ} {g : H}
    (hu : Tendsto (fun n => u n - (w n).view.adjoint g) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun n => c n • u n - (w n).view.adjoint g) atTop (𝓝 0) := by
  have hh := hc.smul hu
  rw [smul_zero] at hh
  have h₁ := ((hc.sub_const 1).norm.mul_const ‖g‖)
  rw [sub_self,norm_zero,zero_mul] at h₁
  have he : Tendsto (fun n => (c n-1) • (w n).view.adjoint g) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₁
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((w n).lift_norm _) (norm_nonneg _)
  have ht := hh.add he
  rw [zero_add] at ht
  exact ht.congr' (.of_forall fun n => by rw [smul_sub,sub_smul,one_smul]; abel)

theorem heat_tracking
    (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ) {γ : ℝ} (hγ : 0 < γ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hz : Tendsto s atTop (𝓝 0)) :
    let F n := heatProfile (timeRatio (w n) (mul_pos hγ (hs n)))
    Tendsto F atTop (𝓝 (heatProfile ⟨γ*σ,mul_pos hγ hp⟩)) ∧
    ∀ f : H, Tendsto (fun n => spectral (w n) cube_one (F n) ((w n).view.adjoint f) -
      (w n).view.adjoint (rareEuclideanHeatAtTime (γ*σ) f)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => γ*s n/(w n).t) atTop (𝓝 (γ*σ)) := by
    simpa only [mul_div_assoc] using ht.const_mul γ
  let F n := heatProfile (timeRatio (w n) (mul_pos hγ (hs n)))
  have hf : Tendsto F atTop (𝓝 (heatProfile ⟨γ*σ,mul_pos hγ hp⟩)) :=
    (heatProfile.continuous.tendsto _).comp
    (curve_limit w (fun n => mul_pos hγ (hs n)) (mul_pos hγ hp) hm)
  dsimp only
  refine ⟨hf,extend_profile w (F := F) hf (rareEuclideanHeatAtTime (γ*σ)) ?_⟩
  intro k
  have hh : Tendsto (fun n => Real.exp (-(γ*s n))) atTop (𝓝 1) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero] using (Real.continuous_exp.tendsto _).comp (hz.const_mul γ).neg
  refine (scale_lift w (u := fun n => terminalSmoothing γ (s n) hγ.le (hs n) ((w n).view.adjoint k.asLp))
    (c := fun n => Real.exp (-(γ*s n))) (g := rareEuclideanHeatAtTime (γ*σ) k.asLp)
    (free_heat_test w hw hs hp hγ ht k) hh).congr' (.of_forall fun n => ?_)
  exact congrArg (fun y => y - (w n).view.adjoint (rareEuclideanHeatAtTime (γ*σ) k.asLp))
    (heat_identity (w n) (hs n) hγ ((w n).view.adjoint k.asLp)).symm

theorem heat_limit
    (hw : Tendsto (fun n => (w n).L) atTop atTop)
    (ha : ∀ n, matrixCube (A n) (1/8)) (hn : Tendsto A atTop (𝓝 (Bᵀ*B)))
    (hs : ∀ n, 0 < s n) (hp : 0 < σ) {γ : ℝ} (hγ : 0 < γ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hz : Tendsto s atTop (𝓝 0)) (v : H) :
    Tendsto (fun n => Shield.Alarm.Mass.heat (matrixHeat (A n) (ha n)) (γ*s n)
      ((w n).view.adjoint v) -
      (w n).view.adjoint (revertOp h (rareEuclideanHeatAtTime (γ*σ)) v)) atTop (𝓝 0) := by
  obtain ⟨hf,he⟩ := heat_tracking w hw hs hp hγ ht hz
  have hh := profile_limit h w ha hw hn hf (unitary h v)
    (rareEuclideanHeatAtTime (γ*σ) (unitary h v)) (he _)
  simp only [LinearIsometryEquiv.symm_apply_apply,heat_spectral] at hh
  exact hh

end Transfer
end Critical.Modes.Anisotropic
