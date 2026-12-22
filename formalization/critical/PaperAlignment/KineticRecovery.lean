import PaperAlignment.KineticRetained
import PaperAlignment.KineticCost

/-! The retained square for an arbitrary fixed upper energy bound. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance generalRecoverUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000


open Modes.Anisotropic
variable {b : ℕ → Window} {δ α C c : ℝ} {e : EuclideanRealL2}
  {u : ℕ → UnitTorusDomain} {A : ℕ → KineticMatrix}

namespace History
variable (x : History b δ)

theorem upper_charge (h : Tight b (fun n => u n) e)
    (hg : ∀ n, matrixCube (A n) (1/8))
    (ha : ∀ n, (b n).a = matrixHeat (A n) (hg n))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in rareIteratedLimit,
      (x.previous l).ratio * (x.previous l).charge (u l.2) ≤ ‖e‖^2 + ε := by
  apply Filter.eventually_curry_iff.mpr
  refine .of_forall fun i => ?_
  have hi := h.upper hg ha hu (fun n => (x.level i n).p.step.pos) (x.positive i) (x.ratio i) hε
  filter_upwards [hi] with n hn
  rw [previous,Step.ratio,Step.charge,← mul_assoc,div_mul_cancel₀ _ (b n).pos.ne']
  exact hn

theorem bounded_test (h : Tight b (fun n => u n) e)
    (hg : ∀ n, matrixCube (A n) (1/8))
    (ha' : ∀ n, (b n).a = matrixHeat (A n) (hg n))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hC : ∀ᶠ n in atTop, (b n).t * Screen.form (b n).A (u n) ≤ C)
    (hd : 0 < δ) (k : RareWeakPDETest)
    (ha : 0 ≤ α) (hc : 0 ≤ c) (hm : x.Marks ha k.asLp c) (hl : x.Light ha k.asLp) :
    δ*(1-Real.sqrt c*‖k.asLp‖)^2 + 2*⟪k.asLp,e⟫_ℝ ≤ ‖e‖^2 + ‖k.asLp‖^2 := by
  have h₁ : Tendsto (fun l => (x.previous l).mark ha k.asLp)
      rareIteratedLimit (𝓝 (Real.sqrt c * ‖k.asLp‖)) := by
    unfold Marks at hm
    simpa only [Step.mark,Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc] using hm.sqrt
  have h₂ := (h.weak k.asLp).comp iterated_second
  have h₃ := (((h₁.const_sub 1).pow 2).const_mul δ).add (h₂.const_mul 2)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  apply le_of_tendsto h₃
  filter_upwards [x.upper_charge h hg ha' hu hε',iterated_second.eventually hC,hl _ hε',
    (x.small.mul_const (Step.boundedError C α k)).eventually
      (ge_mem_nhds (show 0 * Step.boundedError C α k < ε/3 by simpa using hε')),
    iterated_second.eventually ((Direct.cleanScale h.period).ready k)] with l h₄ h₉ h₅ h₆ h₇
  obtain ⟨q,hq,_,_,he⟩ := h₇
  have h₈ := (x.previous l).bounded_retained hd (u l.2) (hu l.2) h₉ ha k q hq he
  refine h₈.trans ?_
  linarith only [h₄,h₅,h₆]


end History

variable {x : History b δ}

theorem History.recover_bounded (h : Tight b (fun n => u n) e)
    (hg : ∀ n, matrixCube (A n) (1/8))
    (ha' : ∀ n, (b n).a = matrixHeat (A n) (hg n))
    (hu : ∀ n, ‖(u n:UnitTorusL2)‖ = 1)
    (hC : ∀ᶠ n in atTop, (b n).t * Screen.form (b n).A (u n) ≤ C)
    (hd : 0 < δ)
    (l : Direct.List) (ha : 0 ≤ α) (hc : 0 ≤ c)
    (hm : ∀ i, x.Marks ha (l.probe i).asLp c)
    (hl : ∀ i, x.Light ha (l.probe i).asLp) : c * ‖e‖^2 = 1 := by
  let S := {f : EuclideanRealL2 | δ*(1-Real.sqrt c*‖f‖)^2 + 2*⟪f,e⟫_ℝ ≤ ‖e‖^2 + ‖f‖^2}
  have hs : IsClosed S := by
    apply isClosed_le
    · exact (continuous_const.mul
        ((continuous_const.sub (continuous_const.mul continuous_norm)).pow 2)).add
        (continuous_const.mul (continuous_id.inner continuous_const))
    · exact continuous_const.add (continuous_norm.pow 2)
  have he : δ*(1-Real.sqrt c*‖e‖)^2 + 2*⟪e,e⟫_ℝ ≤ ‖e‖^2 + ‖e‖^2 := by
    refine closure_minimal ?_ hs (l.dense e)
    rintro _ ⟨i,rfl⟩
    exact x.bounded_test h hg ha' hu hC hd _ ha hc (hm i) (hl i)
  rw [real_inner_self_eq_norm_sq] at he
  have hh : (1-Real.sqrt c*‖e‖)^2 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hd) (sq_nonneg _)
    linarith only [he]
  have hv := (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have ha' := congrArg (fun z : ℝ => z^2) hv
  simpa only [mul_pow,Real.sq_sqrt hc,one_pow] using ha'


#print axioms History.recover_bounded
end Critical.Shield.Alarm.Selection
