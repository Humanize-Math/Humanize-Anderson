import PaperAlignment.KineticMaskStrong

/-! Transfer the heat multiplier in the moving domain. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingHeatUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


variable {s : ℕ → ℝ} {σ : ℝ} {A : ℕ → KineticMatrix}

def heatProfile : C(Time,C(RareHeatInterval,ℝ)) :=
  curve ⟨Subtype.val,continuous_subtype_val⟩

theorem heat_spectral (b : Window) (hg : matrixCube G (1/8)) {s : ℝ} (hs : 0 < s)
    (u : UnitTorusL2) :
    spectral b hg (heatProfile (timeRatio b hs)) u =
      Shield.Alarm.Mass.heat (matrixHeat G hg) s u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [spectral_repr,Shield.Alarm.Mass.heat_repr _ hs]
  change ((toHeat (timeRatio b hs,point b hg k)).val:ℂ) * _ =
    (freeHeatSymbol s (matrixSymbol G k):ℂ) * _
  rw [toHeat_eval]
  simp only [timeRatio,rate,freeHeatSymbol]
  rw [show -(s/b.t) * (b.t * matrixSymbol G k) =
    -s * matrixSymbol G k by field_simp [b.pos.ne']; ring]

theorem heat_identity (b : Window) {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (u : UnitTorusL2) :
    spectral b cube_one (heatProfile (timeRatio b (mul_pos hγ hs))) u =
      Real.exp (-(γ*s)) • terminalSmoothing γ s hγ.le hs u := by
  rw [heat_spectral]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  change _ = (torusOperatorFourierBasis 1).repr
    ((Real.exp (-(γ*s)):ℂ) • terminalSmoothing γ s hγ.le hs u) k
  rw [Shield.Alarm.Mass.heat_repr _ (mul_pos hγ hs),map_smul,lp.coeFn_smul,Pi.smul_apply,
    terminalSmoothing_repr,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  change ((Real.exp (-(γ*s)*matrixSymbol 1 k)):ℂ) * _ =
    ((Real.exp (-(γ*s) + -(γ*s*frequency k))):ℂ) * _
  rw [matrixSymbol_one,show massiveFrequency 1 k = 1+frequency k from rfl]
  ring_nf

theorem free_heat_test (hper : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ) {γ : ℝ} (hγ : 0 < γ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) (k : RareWeakPDETest) :
    Tendsto (fun n => terminalSmoothing γ (s n) hγ.le (hs n) ((w n).view.adjoint k.asLp) -
      (w n).view.adjoint (rareEuclideanHeatAtTime (γ*σ) k.asLp)) atTop (𝓝 0) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hc' (n) : 0 < γ*(L n ^ 2 * s n) :=
    mul_pos hγ (mul_pos (sq_pos_of_pos (w n).lpos) (hs n))
  have hh : Tendsto (fun n => γ*(L n ^ 2 * s n)) atTop (𝓝 (γ*σ)) := by
    refine (ht.const_mul γ).congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm (s n)]
  have he := tendsto_rareCenteredHeat_strong L _ hL hc' (mul_pos hγ hp) hper hh k.asLp
  rw [tendsto_iff_norm_sub_tendsto_zero] at he ⊢
  simp only [sub_zero,rareEuclideanHeatAtTime,dif_pos (mul_pos hγ hp)]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_support_subset_rareCenteredOpenCell hper k] with n hn
  obtain ⟨hr,hh⟩ := (w n).real_test k hn
  have hd := (w n).heat_lift (hs n) hγ hr
  rw [hh] at hd
  rw [hd,← map_sub]
  exact (w n).lift_norm _

end Transfer
end Critical.Modes.Anisotropic
