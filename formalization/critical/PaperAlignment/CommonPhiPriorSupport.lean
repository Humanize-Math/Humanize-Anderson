import PaperAlignment.CommonPhiFrame

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiPriorSupportFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiPriorSupportFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiPriorSupportFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow


/-- A fixed coefficient, common to every probe and earlier layer. -/
def weight (δ H J : ℝ) := (1-J*(8*δ*(2*H+1)))/2

theorem weight_bounds {δ H J : ℝ} (hd : 0 < δ) (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (hg : J*(8*δ*(2*H+1)) < 1) :
    0 < weight δ H J ∧ weight δ H J ≤ 1/2 ∧
      J/(1-weight δ H J)*(8*δ*(2*H+1)) < 1 := by
  have hp := zero_lt_one.trans_le hJ
  have hh : 0 < J*(8*δ*(2*H+1)) := by positivity
  unfold weight
  refine ⟨half_pos (sub_pos.mpr hg),by linarith only [hh],?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith only [hh])]
  linarith only [hg]

/-- One observed quadratic form, including only a positive multiple of
the mark. There is no lower tail and no fitted mean parameter. -/
def excess {δ α : ℝ} {w : Window} (x : Step w δ)
    (ha : 0 ≤ α) (J v : ℝ) (f : EuclideanRealL2) :=
  x.cost ha f + δ*v*(x.mark ha f ^ 2 - J*‖f‖^2)

private theorem support {v δ : ℝ} (hv : 0 < v) (hd : 0 < δ) (m : ℝ) :
    δ*v*(1-v) ≤ δ*(1-m)^2 + δ*v*m^2 := by
  have h₁ := mul_nonneg hd.le (sq_nonneg (1-m-v))
  have h₂ := mul_nonneg (mul_nonneg hd.le hv.le) (sq_nonneg (1-m))
  linarith only [h₁,h₂]

variable {b : ℕ → Window} {δ α J v : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} (x : History b δ)

def SmallExcess (ha : 0 ≤ α) (J v : ℝ) (f : EuclideanRealL2) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in rareIteratedLimit, excess (x.previous l) ha J v f ≤ ε

theorem support_test (h : Lift p e) (hd : 0 < δ) (hv : 0 < v) (k : RareWeakPDETest)
    (ha : 0 ≤ α) (hl : SmallExcess x ha J v k.asLp) :
    δ*v*(1-v-J*‖k.asLp‖^2) + 2*⟪k.asLp,e⟫_ℝ ≤ ‖e‖^2 + ‖k.asLp‖^2 := by
  have h₂ := (h.weak k.asLp).comp iterated_second
  have h₃ := (h₂.const_mul 2).const_add (δ*v*(1-v-J*‖k.asLp‖^2))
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
  have h₉ := support hv hd ((x.previous l).mark ha k.asLp)
  unfold excess at h₅
  change δ*v*(1-v-J*‖k.asLp‖^2) + 2*⟪k.asLp,(p l.2).image⟫_ℝ ≤ _
  linarith only [h₄,h₅,h₆,h₈,h₉]

variable {x : History b δ}
theorem recover_lower (h : Lift p e) (hd : 0 < δ) (hv : 0 < v)
    (l : Direct.List) (ha : 0 ≤ α) (hl : ∀ i, SmallExcess x ha J v (l.probe i).asLp) :
    1-v ≤ J*‖e‖^2 := by
  let S := {f : EuclideanRealL2 | δ*v*(1-v-J*‖f‖^2) + 2*⟪f,e⟫_ℝ ≤ ‖e‖^2 + ‖f‖^2}
  have hs : IsClosed S := by
    apply isClosed_le
    · exact (continuous_const.mul
        (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2)))).add
        (continuous_const.mul (continuous_id.inner continuous_const))
    · exact continuous_const.add (continuous_norm.pow 2)
  have he : δ*v*(1-v-J*‖e‖^2) + 2*⟪e,e⟫_ℝ ≤ ‖e‖^2 + ‖e‖^2 := by
    refine closure_minimal ?_ hs (l.dense e)
    rintro _ ⟨i,rfl⟩
    exact support_test x h hd hv _ ha (hl i)
  rw [real_inner_self_eq_norm_sq] at he
  apply sub_nonpos.mp
  apply le_of_mul_le_mul_left _ (mul_pos hd hv)
  linarith only [he]

end Shadow
end Critical.Shield.Alarm.Selection
