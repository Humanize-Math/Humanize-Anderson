import PaperAlignment.CommonPhiShadow
import Critical.GapComparison

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiEnvelopeFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiEnvelopeFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiEnvelopeFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow

/-! Earlier correction terms need only a one-sided upper envelope. A
half-time isotropic majorant works for all admissible symbols, even if
the measurement matrices stay away from the identity. -/

theorem half_envelope (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) :
    (⟪Screen.corr a t u,u⟫_ℂ).re ≤
      (1/2:ℝ)*(⟪freeCorrection 1 (t*(1/2)) zero_lt_one
        (mul_pos ht (by norm_num)) u,u⟫_ℂ).re := by
  let b : ℝ := 1/2
  have hp : 0 < b := by norm_num [b]
  rw [← Screen.corr_iso]
  refine hasSum_le (fun k => ?_) (Screen.corr_sum a ht u)
    ((Screen.corr_sum Screen.iso (mul_pos ht hp) u).mul_left b)
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : b*massiveFrequency 1 k ≤ a.ω k := by
    unfold b
    linarith only [a.lower k]
  refine (Screen.corr_antitone ht (mul_pos hp (massiveFrequency_pos zero_lt_one k)) he).trans_eq ?_
  change correctionSymbol t (b * massiveFrequency 1 k) =
    b * correctionSymbol (t*b) (massiveFrequency 1 k)
  rw [correctionSymbol,correctionSymbol,←mul_assoc,mul_div_assoc b]

variable {b : ℕ → Window} {δ α c : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} (x : History b δ)

theorem kernel (h : Lift p e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in rareIteratedLimit,
      (x.previous l).ratio * (x.previous l).bill (p l.2) ≤ ‖e‖^2 + ε := by
  apply Filter.eventually_curry_iff.mpr
  refine .of_forall fun i => ?_
  let d : ℝ := 1/2
  have hd : 0 < d := by norm_num [d]
  have hi := mul_pos (x.positive i) hd
  have hr : Tendsto (fun n => (x.level i n).s*d / (window (b n)).t) atTop
      (𝓝 (x.time i*d)) := by
    refine ((x.ratio i).mul_const d).congr' (.of_forall fun n => ?_)
    exact div_mul_eq_mul_div _ _ _
  have hk := h.free (fun n => mul_pos (x.level i n).p.step.pos hd) hi hr
  filter_upwards [((hr.mul hk).eventually
    (ge_mem_nhds ((dual_norm e hi).trans_lt (lt_add_of_pos_right _ hε))))] with n hn
  refine le_trans ?_ hn
  let y := x.level i n
  let u := ((p n).low.u : UnitTorusL2)
  change y.s / (b n).t * ((b n).t * (⟪Screen.corr (b n).a y.s u,u⟫_ℂ).re) ≤
    y.s*d / (b n).t * ((b n).t * (⟪freeCorrection 1 (y.s*d) zero_lt_one
      (mul_pos y.p.step.pos hd) u,u⟫_ℂ).re)
  rw [←mul_assoc,div_mul_cancel₀ _ (b n).pos.ne',←mul_assoc,
    div_mul_cancel₀ _ (b n).pos.ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left (half_envelope _ y.p.step.pos u) y.p.step.pos.le

theorem test (h : Lift p e) (hd : 0 < δ) (k : RareWeakPDETest)
    (ha : 0 ≤ α) (hc : 0 ≤ c) (hm : x.Marks ha k.asLp c) (hl : x.Light ha k.asLp) :
    δ*(1-Real.sqrt c*‖k.asLp‖)^2 + 2*⟪k.asLp,e⟫_ℝ ≤ ‖e‖^2 + ‖k.asLp‖^2 := by
  have h₁ : Tendsto (fun l => (x.previous l).mark ha k.asLp)
      rareIteratedLimit (𝓝 (Real.sqrt c * ‖k.asLp‖)) := by
    unfold History.Marks at hm
    simpa only [Step.mark,Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc] using hm.sqrt
  have h₂ := (h.weak k.asLp).comp iterated_second
  have h₃ := (((h₁.const_sub 1).pow 2).const_mul δ).add (h₂.const_mul 2)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  apply le_of_tendsto h₃
  filter_upwards [kernel x h hε',hl _ hε',
    (x.small.mul_const (Step.error δ α k)).eventually
      (ge_mem_nhds (show 0 * Step.error δ α k < ε/3 by simpa using hε')),
    iterated_second.eventually ((Direct.cleanScale h.period).ready k)] with l h₄ h₅ h₆ h₇
  obtain ⟨q,hq,_,_,he⟩ := h₇
  have h₈ := (x.previous l).retained hd (p l.2) ha k q hq he
  refine h₈.trans ?_
  linarith only [h₄,h₅,h₆]

variable {x : History b δ}

theorem recover (h : Lift p e) (hd : 0 < δ)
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
    exact test x h hd _ ha hc (hm i) (hl i)
  rw [real_inner_self_eq_norm_sq] at he
  have hh : (1-Real.sqrt c*‖e‖)^2 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hd) (sq_nonneg _)
    linarith only [he]
  have hv := (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have ha' := congrArg (fun z : ℝ => z^2) hv
  simpa only [mul_pow,Real.sq_sqrt hc,one_pow] using ha'

end Shadow
end Critical.Shield.Alarm.Selection
