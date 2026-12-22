import Critical.StayOuter
import FixedMass.DistributionModes

/-!
# Multiplication by the test preserves the physical domain

A Fourier character shifts the resolvent multiplier by its frequency.
The ratio of the two eigenvalues grows at most quadratically in that
shift. Absolute summability with this weight allows the multiplication
series to converge both on L² and after conjugation by the free inverse.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

private def phase (k : Grid 4) : FieldSample := torusFourierMonomial (L := 1) k

private theorem phase_norm (k : Grid 4) : ‖phase k‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  simp [phase,torusFourierMonomial,norm_prod,Circle.norm_coe]

private def Mₖ (k : Grid 4) : UnitTorusOperator := torusMultiplication (phase k)

private theorem shift (k l : Grid 4) :
    Mₖ k (torusOperatorMode 1 l) = torusOperatorMode 1 (k+l) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (phase k) (torusOperatorMode 1 l),
    torusOperatorMode_coe (L := 1) l,torusOperatorMode_coe (L := 1) (k+l)]
    with x h₁ h₂ h₃
  rw [Mₖ,h₁,h₂,h₃]
  simp only [phase,torusFourierMonomial,ContinuousMap.coe_mk,torusOperatorModeFn,
    inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,fourier_add,Finset.prod_mul_distrib]

private theorem freq_nn (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem shift_bound (k l : Grid 4) :
    massiveFrequency 1 (k+l) ≤ 2*(1+frequency k)*massiveFrequency 1 l := by
  have ha : frequency (k+l) ≤ 2*frequency k + 2*frequency l := by
    unfold frequency
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [show gridPoint (2*Real.pi/1) (k+l) j =
      gridPoint (2*Real.pi/1) k j + gridPoint (2*Real.pi/1) l j by
        simp [gridPoint,mul_add]]
    nlinarith only [sq_nonneg (gridPoint (2*Real.pi/1) k j - gridPoint (2*Real.pi/1) l j)]
  change 1 + frequency (k+l) ≤ 2*(1+frequency k)*(1+frequency l)
  linarith only [ha,mul_nonneg (freq_nn k) (freq_nn l)]

private def B (k : Grid 4) : UnitTorusOperator :=
  torusFourierMultiplier (fun l => ((massiveFrequency 1 (k+l)/massiveFrequency 1 l : ℝ):ℂ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg zero_le_one (freq_nn k))) fun l => by
      have hp := massiveFrequency_pos zero_lt_one l
      rw [Complex.norm_real,Real.norm_of_nonneg
        (div_nonneg (massiveFrequency_pos zero_lt_one (k+l)).le hp.le),div_le_iff₀ hp]
      exact shift_bound k l

private theorem B_norm (k : Grid 4) : ‖B k‖ ≤ 2*(1+frequency k) := by
  unfold B
  exact torusFourierMultiplier_norm_le _ _ _

private theorem B_mode (k l : Grid 4) :
    B k (torusOperatorMode 1 l) =
      ((massiveFrequency 1 (k+l)/massiveFrequency 1 l:ℝ):ℂ) • torusOperatorMode 1 l := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [B,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : j = l
  · rw [he]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero he,mul_zero,mul_zero]

private abbrev G := bareGreen 1 zero_lt_one

private theorem green_shift (k : Grid 4) (x : UnitTorusL2) :
    G (Mₖ k (B k x)) = Mₖ k (G x) := by
  let e := torusOperatorFourierBasis 1
  have h := e.hasSum_repr x
  apply (((h.mapL (B k)).mapL (Mₖ k)).mapL G).unique
  apply ((h.mapL G).mapL (Mₖ k)).congr_fun
  intro l
  simp only [e,map_smul,torusOperatorFourierBasis_apply,B_mode,shift,G,
    bareGreen_torusOperatorMode]
  have he : massiveFrequency 1 (k+l)/massiveFrequency 1 l * unitGreenMultiplier 1 (k+l) =
      unitGreenMultiplier 1 l := by
    change massiveFrequency 1 (k+l)/massiveFrequency 1 l * (massiveFrequency 1 (k+l))⁻¹ =
      (massiveFrequency 1 l)⁻¹
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀
      (massiveFrequency_pos zero_lt_one _).ne',one_mul]
  rw [smul_smul _ (unitGreenMultiplier 1 (k+l):ℂ),← Complex.ofReal_mul,he]

private theorem shift_norm (k : Grid 4) (x : UnitTorusL2) :
    ‖Mₖ k (B k x)‖ ≤ 2*(1+frequency k)*‖x‖ := by
  have hm : ‖Mₖ k‖ ≤ 1 := (torusMultiplication_norm_le _).trans (phase_norm k)
  exact ((Mₖ k).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans
    (((B k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (B_norm k) (norm_nonneg _))))

private theorem zero_mem : oneMode ∈ UnitTorusDomain := by
  have h := (bareGreen_isDomainInverse 1 zero_lt_one).inDomain oneMode
  rw [oneMode,bareGreen_torusOperatorMode] at h
  have hp : 0 < unitGreenMultiplier 1 0 :=
    inv_pos.mpr (massiveFrequency_pos zero_lt_one 0)
  have he := UnitTorusDomain.smul_mem (unitGreenMultiplier 1 0:ℂ)⁻¹ h
  rw [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul] at he
  exact he

theorem probe {f : UnitTorusL2} (hf : RealProbe f) : Nonempty (Probe f) := by
  let e := torusOperatorFourierBasis 1
  let c := fun k => e.repr f k
  have hw : Summable (fun k => (1+frequency k)*‖c k‖) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one (freq_nn k))
      (norm_nonneg _)) _ hf.2
    exact fun k => mul_le_mul_of_nonneg_right (le_self_pow₀
      (le_add_of_nonneg_right (freq_nn k)) (by decide : (8:ℕ) ≠ 0)) (norm_nonneg _)
  have hs : Summable (fun k => c k • phase k) := by
    apply Summable.of_norm_bounded _ hw
    intro k
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((phase_norm k).trans
      (le_add_of_nonneg_right (freq_nn k))) (norm_nonneg _)
  let ψ := ∑' k, c k • phase k
  have hh (x : UnitTorusL2) :
      HasSum (fun k => c k • Mₖ k x) (torusMultiplication ψ x) := by
    have hu := (hs.hasSum.mapL (torusMultiplicationCLM (L := 1))).mapL
      (ContinuousLinearMap.apply ℂ UnitTorusL2 x)
    simpa only [map_smul,ContinuousLinearMap.apply_apply,torusMultiplicationCLM_apply,ψ,Mₖ]
      using hu
  have hψ : torusMultiplication ψ oneMode = f := by
    apply (hh oneMode).unique
    apply (e.hasSum_repr f).congr_fun
    intro k
    simp only [e,c,oneMode,shift,add_zero,torusOperatorFourierBasis_apply]
  have hd (u : UnitTorusDomain) : torusMultiplication ψ u ∈ UnitTorusDomain := by
    let x := bareDomainOperator 1 u
    have hsum : Summable (fun k => c k • Mₖ k (B k x)) := by
      apply Summable.of_norm_bounded _ (hw.mul_left (2*‖x‖))
      intro k
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (shift_norm k x) (norm_nonneg _)).trans_eq (by ring)
    have he : G (∑' k, c k • Mₖ k (B k x)) = torusMultiplication ψ (G x) := by
      apply (hsum.hasSum.mapL G).unique
      apply (hh (G x)).congr_fun
      intro k
      rw [map_smul,green_shift]
    rw [show G x = (u:UnitTorusL2) from
      (bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u] at he
    rw [← he]
    exact (bareGreen_isDomainInverse 1 zero_lt_one).inDomain _
  exact ⟨⟨ψ,hψ,hψ ▸ hd ⟨oneMode,zero_mem⟩,hd⟩⟩

end Critical.Trajectory.FirstContact.Outer
