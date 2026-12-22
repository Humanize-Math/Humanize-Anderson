import Critical.AlarmGraphTests

/-! Scale separation implies that removing the testing heat factor
costs a vanishing amount on every fixed Euclidean vector. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

theorem iterated_second : Tendsto (Prod.snd : ℕ × ℕ → ℕ) rareIteratedLimit atTop :=
  tendsto_atTop.2 fun j => Filter.eventually_curry_iff.2 (.of_forall fun _ => eventually_ge_atTop j)

structure TestingScale (w : ℕ → Window) where
  period : Tendsto (fun n => (w n).L) atTop atTop
  α : ℝ
  nonnegative : 0 ≤ α
  τ : ℕ × ℕ → ℝ
  positive : ∀ i, 0 < τ i
  small : Tendsto (fun i => τ i/(w i.2).t) rareIteratedLimit (𝓝 0)

namespace TestingScale
variable {w : ℕ → Window} (d : TestingScale w)

def S (i : ℕ × ℕ) := terminalSmoothing d.α (d.τ i) d.nonnegative (d.positive i)
def test (k : RareWeakPDETest) (i : ℕ × ℕ) := d.S i ((w i.2).view.adjoint k.asLp)

theorem contract (i : ℕ × ℕ) (u : UnitTorusL2) : ‖d.S i u‖ ≤ ‖u‖ :=
  ((d.S i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖d.S i‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _))

include d in
theorem vanishing : Tendsto (fun n => (w n).t) atTop (𝓝 0) := by
  simp_rw [← Window.inv_sq]
  exact ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp d.period).inv_tendsto_atTop

def energy (k : RareWeakPDETest) := ‖k.negativeLaplacianAsLp‖ + ‖k.asLp‖

include d in
theorem ready (k : RareWeakPDETest) :
    ∀ᶠ n in atTop, ∃ q : UnitTorusDomain, (q:UnitTorusL2) = (w n).view.adjoint k.asLp ∧
      (w n).view q = k.asLp ∧ (w n).t • bareDomainOperator 1 q =
        (w n).view.adjoint (k.negativeLaplacianAsLp + (w n).t • k.asLp) ∧
      (w n).t * ‖bareDomainOperator 1 q‖ ≤ energy k := by
  filter_upwards [eventually_support_subset_rareCenteredOpenCell d.period k,
    d.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn ht
  obtain ⟨q,hq,hw,he⟩ := (w n).probe k hn
  refine ⟨q,hq,hw,he,?_⟩
  have hh := congrArg norm he
  rw [norm_smul,Real.norm_of_nonneg (w n).pos.le] at hh
  rw [hh]
  refine ((w n).lift_norm _).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
  rw [norm_smul,Real.norm_of_nonneg (w n).pos.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.le

theorem remove (k : RareWeakPDETest) :
    Tendsto (fun i => d.test k i - (w i.2).view.adjoint k.asLp)
      rareIteratedLimit (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have h : Tendsto (fun i => d.α * (d.τ i/(w i.2).t) * energy k)
      rareIteratedLimit (𝓝 0) := by
    simpa using (d.small.const_mul d.α).mul_const (energy k)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((iterated_second.eventually (d.ready k)).mono fun i hi => ?_) h
  obtain ⟨q,hq,_,_,he⟩ := hi
  rw [test,← hq]
  refine (smooth_loss d.nonnegative (d.positive i) q).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg d.nonnegative (div_nonneg (d.positive _).le (w i.2).pos.le)))
  have ht := (w i.2).pos
  exact le_of_eq (by field_simp; ring)

theorem remove_all (g : EuclideanRealL2) :
    Tendsto (fun i => d.S i ((w i.2).view.adjoint g) - (w i.2).view.adjoint g)
      rareIteratedLimit (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt g
    (show 0 < ε/3 by positivity)
  rw [dist_eq_norm] at hk
  filter_upwards [Metric.tendsto_nhds.mp (d.remove k) (ε/3) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  let T := (w i.2).view.adjoint
  have h₀ : ‖T (g-k.asLp)‖ < ε/3 := ((w i.2).lift_norm _).trans_lt hk
  have h₁ := (d.contract i _).trans_lt h₀
  have he : d.S i (T g)-T g =
      d.S i (T (g-k.asLp)) + (d.test k i-T k.asLp) - T (g-k.asLp) := by
    unfold test T
    rw [map_sub,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  change ‖d.test k i - T k.asLp‖ < ε/3 at hi
  linarith only [h₀,h₁,hi]

end TestingScale
end Critical.Shield.Alarm

