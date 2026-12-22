import Critical.ScoreRetained

/-! Passing the earlier square to the two-scale limit. The current
probe table may vary with n. Only unmarked and marked readings on
a countable collection of compact smooth tests are used. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

structure History (b : ℕ → Window) (δ : ℝ) where
  level : ℕ → ∀ n, Step (b n) δ
  time : ℕ → ℝ
  positive : ∀ i, 0 < time i
  vanishes : Tendsto time atTop (𝓝 0)
  ratio : ∀ i, Tendsto (fun n => (level i n).ratio) atTop (𝓝 (time i))

namespace History
variable {b : ℕ → Window} {δ α c : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} (x : History b δ)

def previous (l : ℕ × ℕ) := x.level l.1 l.2

theorem small :
    Tendsto (fun l => (x.previous l).ratio) rareIteratedLimit (𝓝 0) :=
  tendsto_rareIteratedLimit_of_fixed_limits (b := x.time) x.ratio x.vanishes

theorem kernel (h : Rays p e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in rareIteratedLimit,
      (x.previous l).ratio * (x.previous l).bill (p l.2) ≤ ‖e‖^2 + ε := by
  apply Filter.eventually_curry_iff.mpr
  refine .of_forall fun i => ?_
  have hi := x.positive i
  have hc : x.time i * ⟪e,rareEuclideanCorrection hi e⟫_ℝ ≤ ‖e‖^2 := by
    refine (mul_le_mul_of_nonneg_left ((real_inner_le_norm e _).trans
      (mul_le_mul_of_nonneg_left ((rareEuclideanCorrection hi).le_of_opNorm_le
        (rareEuclideanCorrection_norm_le hi) _) (norm_nonneg e))) hi.le).trans_eq ?_
    field_simp
    exact (sq _).symm
  have hk := h.corr (fun n => (x.level i n).p.step.pos) hi (x.ratio i)
  exact ((x.ratio i).mul hk).eventually
    (ge_mem_nhds (hc.trans_lt (lt_add_of_pos_right _ hε)))

def Marks (ha : 0 ≤ α) (f : EuclideanRealL2) (c : ℝ) :=
  Tendsto (fun l => (x.previous l).mark ha f ^ 2)
    rareIteratedLimit (𝓝 (c*‖f‖^2))

def Light (ha : 0 ≤ α) (f : EuclideanRealL2) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in rareIteratedLimit, (x.previous l).cost ha f ≤ ε

theorem test (h : Rays p e) (hd : 0 < δ) (k : RareWeakPDETest)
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
  filter_upwards [x.kernel h hε',hl _ hε',
    (x.small.mul_const (Step.error δ α k)).eventually
      (ge_mem_nhds (show 0 * Step.error δ α k < ε/3 by simpa using hε')),
    iterated_second.eventually ((Direct.cleanScale h.period).ready k)] with l h₄ h₅ h₆ h₇
  obtain ⟨q,hq,_,_,he⟩ := h₇
  have h₈ := (x.previous l).retained hd (p l.2) ha k q hq he
  refine h₈.trans ?_
  linarith only [h₄,h₅,h₆]

end History
end Critical.Shield.Alarm.Selection

