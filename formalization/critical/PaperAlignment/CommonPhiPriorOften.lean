import PaperAlignment.CommonPhiPriorFinite

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance commonPhiPriorOftenFact1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiPriorOftenFact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance commonPhiPriorOftenFact3 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 720000
namespace Shadow
open private support from PaperAlignment.CommonPhiPriorSupport

variable {b : ℕ → Window} {δ α J v : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} (x : History b δ)

def ReturnsBelow (ha : 0 ≤ α) (J v : ℝ) (f : EuclideanRealL2) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ l in rareIteratedLimit, excess (x.previous l) ha J v f ≤ ε

theorem support_often (h : Lift p e) (hd : 0 < δ) (hv : 0 < v) (k : RareWeakPDETest)
    (ha : 0 ≤ α) (hl : ReturnsBelow x ha J v k.asLp) :
    δ*v*(1-v-J*‖k.asLp‖^2) + 2*⟪k.asLp,e⟫_ℝ ≤ ‖e‖^2 + ‖k.asLp‖^2 := by
  have h₂ := (h.weak k.asLp).comp iterated_second
  have h₃ := (h₂.const_mul 2).const_add (δ*v*(1-v-J*‖k.asLp‖^2))
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  apply le_of_tendsto_of_frequently h₃
  refine ((hl _ hε').and_eventually ((kernel x h hε').and
    (((x.small.mul_const (Step.error δ α k)).eventually
      (ge_mem_nhds (show 0 * Step.error δ α k < ε/3 by simpa using hε'))).and
    (iterated_second.eventually ((Direct.cleanScale h.period).ready k))))).mono ?_
  rintro l ⟨h₅,h₄,h₆,h₇⟩
  obtain ⟨q,hq,_,_,he⟩ := h₇
  have h₈ := (x.previous l).retained hd (p l.2) ha k q hq he
  have h₉ := support hv hd ((x.previous l).mark ha k.asLp)
  unfold excess at h₅
  change δ*v*(1-v-J*‖k.asLp‖^2) + 2*⟪k.asLp,(p l.2).image⟫_ℝ ≤ _
  linarith only [h₄,h₅,h₆,h₈,h₉]

variable {x : History b δ}
theorem recover_often (h : Lift p e) (hd : 0 < δ) (hv : 0 < v)
    (l : Direct.List) (ha : 0 ≤ α) (hl : ∀ i, ReturnsBelow x ha J v (l.probe i).asLp) :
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
    exact support_often x h hd hv _ ha (hl i)
  rw [real_inner_self_eq_norm_sq] at he
  apply sub_nonpos.mp
  apply le_of_mul_le_mul_left _ (mul_pos hd hv)
  linarith only [he]

end Shadow
end Critical.Shield.Alarm.Selection
