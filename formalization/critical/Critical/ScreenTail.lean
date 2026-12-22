import Critical.DampingTail
import Critical.ScreenCount
import Critical.GapComparison
import Mathlib.Logic.Denumerable

/-! The screening correction at the damped endpoint in §13. Its
anisotropic Fourier coefficients are dominated by the isotropic
coefficients at half time. The same trace constant as in the spectral
counting theorem controls the entire nuclear approximation. -/
noncomputable section
namespace Critical
open FixedMass PAM4D Filter Topology ShortTest
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

/-- Finite orthogonal truncations approximate a summable diagonal in
operator norm and use at most its uniform finite-sum bound. -/
theorem ShortTest.diagonal_tail (v : SpectralBasis) (T : UnitTorusOperator)
    (z : ℕ → ℂ) {F : ℝ} (hd : ∀ i, T (v i) = z i • v i)
    (hs : ∀ J : Finset ℕ, ∑ i ∈ J, ‖z i‖ ≤ F) : NuclearTail T F 0 := by
  have ha := summable_of_sum_le (fun i => norm_nonneg (z i)) hs
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (ha.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hε)))
  have hb (i : ℕ) (hi : i ∉ Finset.range n) : ‖z i‖ ≤ ε/2 :=
    (hn i (le_of_not_gt fun h => hi (Finset.mem_range.mpr h))).le
  obtain ⟨m,u,w,b,hm,hc,he⟩ := finite_diagonal v T z (Finset.range n)
    (half_pos hε).le hd hb (ε/2) (half_pos hε)
  exact ⟨m,u,w,b,hm,hc.trans (hs _),by simpa only [add_halves,zero_add] using he⟩

namespace RealAxis.HeatSymbol

private theorem enumerate (e : ℕ ≃ Grid 4) :
    ∃ v : SpectralBasis, ∀ i, v i = torusOperatorFourierBasis 1 (e i) := by
  let E := torusOperatorFourierBasis 1
  have ho := E.orthonormal.comp e e.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (E ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp,E.dense_span]
  exact ⟨HilbertBasis.mk ho hd,fun i => congrFun (HilbertBasis.coe_mk ho hd) i⟩

private theorem on_mode {T : UnitTorusOperator} {b : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (b k:ℂ)*(torusOperatorFourierBasis 1).repr u k) (k : Grid 4) :
    T (torusOperatorFourierBasis 1 k) = (b k:ℂ) • torusOperatorFourierBasis 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = k
  · rw [hi]
  · rw [HilbertBasis.repr_apply_apply,
      (torusOperatorFourierBasis 1).orthonormal.inner_eq_zero hi,mul_zero,mul_zero]

variable (a : HeatSymbol)

theorem L_mode (s : ℝ) (k : Grid 4) :
    a.L s (torusOperatorFourierBasis 1 k) =
      (correctionSymbol (time s) (a.ω k):ℂ) • torusOperatorFourierBasis 1 k :=
  on_mode (b := fun j => correctionSymbol (time s) (a.ω j))
    (fun u j => by rw [L,torusFourierMultiplier_repr]) k

private theorem symbol_le {s u : ℝ} (hu : 0 < u) (hst : 2*u ≤ time s) (k : Grid 4) :
    correctionSymbol (time s) (a.ω k) ≤ correctionSymbol u (massiveFrequency 1 k) := by
  have ht := time_pos s
  have hb : u/time s ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith only [hst])
  have he : u/time s * massiveFrequency 1 k ≤ a.ω k := by
    linarith only [mul_le_mul_of_nonneg_right hb (massiveFrequency_pos zero_lt_one k).le,
      a.lower k]
  have h := Screen.corr_rescale ht (massiveFrequency_pos zero_lt_one k)
    (div_pos hu ht) (by linarith only [hb]) he
  rw [mul_div_cancel₀ _ ht.ne'] at h
  exact h

theorem nuclearTail_of_time (s : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hst : 2*u ≤ time s) :
    NuclearTail (a.L s) (ScreenCount.traceConstant * u⁻¹ ^ 3) 0 := by
  let e : ℕ ≃ Grid 4 := Classical.choice inferInstance
  obtain ⟨v,hv⟩ := enumerate e
  have hf (i : ℕ) : freeCorrection 1 u zero_lt_one hu (v i) =
      (correctionSymbol u (massiveFrequency 1 (e i)):ℂ) • v i := by
    rw [hv]
    exact on_mode (b := fun j => correctionSymbol u (massiveFrequency 1 j))
      (freeCorrection_repr zero_lt_one hu) _
  refine diagonal_tail v _ (fun i => (correctionSymbol (time s) (a.ω (e i)):ℂ))
    (fun i => by rw [hv,a.L_mode]) ?_
  intro J
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (GapCount.exists_trace.choose_spec.2 hu hu' v J)
  simp only [hf,inner_smul_right,inner_self_eq_norm_sq_to_K,
    v.orthonormal.norm_eq_one,RCLike.ofReal_one,Complex.ofReal_one,one_pow,mul_one,
    Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg (correctionSymbol_pos (time_pos s) (a.pos (e i))).le]
  exact a.symbol_le hu hst _

/-- The same cost applies at every nonpositive log radius. At smaller
radii the inverse sixth power of the radius gives the stated growth. -/
theorem nuclearTail (s : ℝ) :
    NuclearTail (a.L s) (8*ScreenCount.traceConstant*Real.exp (6*max s 0)) 0 := by
  let w := max s 0
  have hw : 0 ≤ w := le_max_right _ _
  have ht : time w ≤ time s := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) 2
  have hb : time w ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
    linarith only [hw]))
  have h := a.nuclearTail_of_time s (half_pos (time_pos w)) (by linarith only [hb])
    (by linarith only [ht])
  have he : Real.exp (6*w) = Real.exp w ^ 6 := by
    simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul w 6)
  have hc : ScreenCount.traceConstant * ((time w / 2)⁻¹) ^ 3 =
      8*ScreenCount.traceConstant*Real.exp (6*w) := by
    rw [time,Real.exp_neg,inv_div,inv_pow,div_inv_eq_mul,he]
    ring
  exact h.mono hc.le le_rfl

theorem nuclearTail_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    NuclearTail (a.L s) (8*ScreenCount.traceConstant*Real.exp (6*s)) 0 := by
  simpa only [max_eq_left hs] using a.nuclearTail s

end RealAxis.HeatSymbol
end Critical
