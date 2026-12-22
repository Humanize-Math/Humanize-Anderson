import PaperAlignment.StayJet
import Critical.OuterLocalization

/-! The outer multiplier and commutator need just one power of 1+|k|².
Reuse the estimates of StayProbe and OuterComm for individual waves.
Only the passage to the test and the final quantification change. -/
noncomputable section
namespace PaperAlignment.StayOuter
open Critical (frequency StayProbe)
open Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
open Critical.Modes
section
open private phase
  phase_norm
  Mₖ
  shift
  B
  green_shift
  shift_norm
  zero_mem
  freq_nn
  G
  from Critical.StayProbe

theorem probe_three {f : UnitTorusL2} (hf : StayProbe f) : Nonempty (Probe f) := by
  let e := torusOperatorFourierBasis 1
  let c := fun k => e.repr f k
  have hw : Summable (fun k => (1+frequency k)*‖c k‖) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one (freq_nn k))
      (norm_nonneg _)) _ hf.2
    exact fun k => mul_le_mul_of_nonneg_right (le_self_pow₀
      (le_add_of_nonneg_right (freq_nn k)) (by decide : (3:ℕ) ≠ 0)) (norm_nonneg _)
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

end
namespace Commutator
open private coeff_apply
  coeff
  term
  term_norm
  term_coeff
  monomial
  monomial_norm
  M
  M_norm
  M_shift
  radius
  radius_nn
  freq_nn
  weight from Critical.OuterComm

variable {Ω : Type*} (a : Setup Ω)
variable {f : UnitTorusL2}

private theorem summable_weight (hf : StayProbe f) : Summable (weight f) := by
  apply Summable.of_nonneg_of_le (fun q => mul_nonneg (add_nonneg zero_le_one (freq_nn q))
    (norm_nonneg _)) _ hf.2
  intro q
  change (1+frequency q)*‖coeff q f‖ ≤ _
  rw [coeff_apply]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_right (freq_nn q))
    (by decide : (3:ℕ) ≠ 0)) (norm_nonneg _)

private theorem multiplication (hf : StayProbe f) (b : Probe f) (x : UnitTorusL2) :
    HasSum (fun q => coeff q f • M q x) (torusMultiplication b.ψ x) := by
  have hs : Summable (fun q => coeff q f • monomial q) := by
    apply Summable.of_norm_bounded _ (summable_weight hf)
    intro q
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((monomial_norm q).trans
      (le_add_of_nonneg_right (freq_nn q))) (norm_nonneg _)
  let A := torusMultiplication (∑' q, coeff q f • monomial q)
  have hA (y : UnitTorusL2) : HasSum (fun q => coeff q f • M q y) (A y) := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply,torusMultiplicationCLM_apply,A,M] using
      (hs.hasSum.mapL (torusMultiplicationCLM (L := 1))).mapL
        (ContinuousLinearMap.apply ℂ UnitTorusL2 y)
  have he (k) : A (torusOperatorMode 1 k) = torusMultiplication b.ψ (torusOperatorMode 1 k) := by
    have hm : torusMultiplication b.ψ (M k oneMode) = M k (torusMultiplication b.ψ oneMode) := by
      unfold M
      apply Lp.ext
      filter_upwards [torusMultiplication_coe b.ψ (torusMultiplication (monomial k) oneMode),
        torusMultiplication_coe (monomial k) (torusMultiplication b.ψ oneMode),
        torusMultiplication_coe b.ψ oneMode,torusMultiplication_coe (monomial k) oneMode]
        with z h₁ h₂ h₃ h₄
      rw [h₁,h₂,h₃,h₄,mul_left_comm]
    rw [b.repr,oneMode,M_shift,add_zero] at hm
    rw [hm]
    apply (hA _).unique
    apply (((torusOperatorFourierBasis 1).hasSum_repr f).mapL (M k)).congr_fun
    intro q
    simp only [map_smul,torusOperatorFourierBasis_apply,M_shift,coeff_apply,add_comm k q]
  have hx := (torusOperatorFourierBasis 1).hasSum_repr x
  have eq : A x = torusMultiplication b.ψ x := by
    apply (hx.mapL A).unique
    apply (hx.mapL (torusMultiplication b.ψ)).congr_fun
    intro k
    simp only [map_smul,torusOperatorFourierBasis_apply,he]
  rw [← eq]
  exact hA x

private theorem series (hf : StayProbe f) (b : Probe f) (u : UnitTorusL2)
    (hs : Summable (term a f u)) : a.bracket b (a.K u) = ∑' q, term a f u q := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  have hx := (multiplication hf b (a.K u)).mapL (coeff l)
  have hy := (multiplication hf b (a.D (a.K u))).mapL (coeff l)
  have ht := (hx.mul_left (matrixSymbol a.G l:ℂ)).sub hy
  have he := ht.unique ((hs.hasSum.mapL (coeff l)).congr_fun (fun q => (term_coeff a f u l q).symm))
  rw [Setup.bracket,map_sub,lp.coeFn_sub,Pi.sub_apply,Setup.D,matrixKinetic_repr]
  simpa only [coeff_apply,Probe.mul,Setup.D] using he

/-- Uniform in the cutoff and in the full matrix cube. The constant only
depends on the test and is independent of its continuous representative. -/
private theorem reduced_commutator {f : UnitTorusL2} (hf : StayProbe f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Probe f) {Ω : Type*} (a : Setup Ω) (u : UnitTorusL2),
      ‖a.bracket b (a.K u)‖ ≤ C*(a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length)*‖u‖ := by
  have hw := summable_weight hf
  refine ⟨192*(∑' q, weight f q),mul_nonneg (by norm_num) (tsum_nonneg fun q =>
    mul_nonneg (add_nonneg zero_le_one (freq_nn q)) (norm_nonneg _)),?_⟩
  intro b Ω a u
  have ht := hw.hasSum.mul_left (192*radius a*‖u‖)
  have hs : Summable (term a f u) := Summable.of_norm_bounded _ ht.summable (term_norm a f u)
  rw [series a hf b u hs]
  refine (hs.hasSum.norm_le_of_bounded ht (term_norm a f u)).trans_eq ?_
  rw [radius]
  ring

/-- A common test-dependent constant for multiplication, the free
generator and both commutators in the outer residual. -/
theorem probe_cost_three {f : UnitTorusL2} (hf : StayProbe f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Probe f) {Ω : Type*} (a : Setup Ω),
      ‖torusMultiplication b.ψ‖ ≤ C ∧ ‖a.D ⟨f,b.mem⟩‖ ≤ C ∧
        ∀ u, ‖a.bracket b (a.K u)‖ ≤ C*(a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length)*‖u‖ := by
  obtain ⟨C,hC,hcomm⟩ := reduced_commutator hf
  let W := ∑' q, weight f q
  have hw : HasSum (weight f) W := (summable_weight hf).hasSum
  have hn : 0 ≤ W := tsum_nonneg fun q =>
    mul_nonneg (add_nonneg zero_le_one (freq_nn q)) (norm_nonneg _)
  refine ⟨1+C+3/2*W,by linarith only [hn,hC],?_⟩
  intro b Ω a
  refine ⟨le_trans (b := W) ?_ (by linarith only [hn,hC]),
    le_trans (b := 3/2*W) ?_ (by linarith only [hC]),?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hn
    intro x
    apply (multiplication hf b x).norm_le_of_bounded (hw.mul_right ‖x‖)
    intro q
    rw [norm_smul]
    have hm := ((M q).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((M_norm q).trans
        (le_add_of_nonneg_right (freq_nn q))) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by unfold weight; ring)
  · let e := torusOperatorFourierBasis 1
    apply (e.hasSum_repr (a.D ⟨f,b.mem⟩)).norm_le_of_bounded (hw.mul_left (3/2))
    intro q
    rw [norm_smul,e.orthonormal.norm_eq_one q,mul_one]
    unfold e
    have hp : 0 < matrixSymbol a.G q := (matrixHeat a.G a.cube).pos q
    rw [Setup.D,matrixKinetic_repr,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hp.le,weight,coeff_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.cube.upper q) (norm_nonneg _)
  · intro u
    exact (hcomm b a u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hn]) (radius_nn a)) (norm_nonneg _))

end Commutator
end PaperAlignment.StayOuter

