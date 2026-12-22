import Critical.RingsAggregate
import Critical.JointVolume

/-! A union of two histories can be treated as a single family of
bounded overlap. Smoothing before the restriction only doubles the
cell radius in the resulting deterministic estimate. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsSmoothInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open scoped ContinuousMap
open Classical Method
variable {R K : ℝ} {β N L τ : ℝ} {g : Setup β}
  (i : Cutoff) (b : Mesh g N (micro L B i)) (hn : 0 < n)
  (F G : ℕ → C(UnitTorus,ℝ)) (l : ℕ)

namespace Patch
variable (p : Patch R K)

def over (s : ℝ) := ⋃ i ∈ p.I, Metric.closedBall (p.center i) s

theorem over_measurable (s : ℝ) : MeasurableSet (p.over s) :=
  Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_closedBall)

theorem over_bound (s : ℝ) (u : UnitTorusL2) : (∫ x, (p.over s).indicator
    (fun y => ‖u y‖^2) x ∂ν₀) ≤ p.total u s := by
  let f (i : p.ι) := (Metric.closedBall (p.center i) s).indicator (fun x => ‖u x‖^2)
  have hi (i) : Integrable (f i) ν₀ := (square_int u).indicator measurableSet_closedBall
  refine (integral_mono ((square_int u).indicator (p.over_measurable s))
    (integrable_finset_sum p.I (fun i _ => hi i)) ?_).trans_eq ?_
  · intro x
    have hh (i : p.ι) (_ : i ∈ p.I) : 0 ≤ f i x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases h : x ∈ p.over s
    · rw [indicator_of_mem h]
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
      exact le_trans (le_of_eq (indicator_of_mem hx (fun y => ‖u y‖^2)).symm)
        (Finset.single_le_sum hh hj)
    rw [indicator_of_not_mem h]
    exact Finset.sum_nonneg hh
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [f,integral_indicator measurableSet_closedBall]
  rfl

theorem from_counts (hd : R < D*Real.sqrt (b.t (l+1)))
    (hf : (b.tiles l).localCount (markedCell b F l) D K)
    (hg : (b.tiles l).localCount (markedCell b G l) D K) :
    ∃ p : Patch R (2*K), activeUnion F G l ⊆ p.over (Real.sqrt (b.t (l+1))) := by
  let c := b.tiles l
  let I := Finset.univ.filter (fun j => markedCell b F l j ∨ markedCell b G l j)
  have ht (x : UnitTorus) : ((I.filter (fun j => x ∈ Metric.closedBall (c.center j) R)).card:ℝ)
      ≤ 2*K := by
    let r := D*Real.sqrt (b.t (l+1))
    have hh : I.filter (fun j => x ∈ Metric.closedBall (c.center j) R) ⊆
        c.litNear (markedCell b F l) x r ∪ c.litNear (markedCell b G l) x r := by
      intro j hj
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hj
      have he := (Metric.mem_closedBall.mp h').trans_lt hd
      rw [Finset.mem_union,c.litNear_iff,c.litNear_iff]
      exact ((Finset.mem_filter.mp h).2).imp (fun a => ⟨he,a⟩) (fun a => ⟨he,a⟩)
    refine (Nat.cast_le.mpr ((Finset.card_le_card hh).trans (Finset.card_union_le _ _))).trans ?_
    rw [Nat.cast_add,two_mul]
    exact add_le_add (hf x) (hg x)
  refine ⟨⟨_,I,c.center,ht⟩,?_⟩
  intro x hx
  refine mem_iUnion₂.mpr ⟨c.label x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,c.near x⟩
  exact Or.imp (fun h => ⟨x,rfl,h⟩) (fun h => ⟨x,rfl,h⟩) hx

theorem smoothed (h : activeUnion F G l ⊆ p.over (Real.sqrt (b.t (l+1))))
    (u : UnitTorusL2) :
    charge F G l (smoothAt b hn l u) ≤ p.total u (2*Real.sqrt (b.t (l+1))) := by
  let t := b.t (l+1)
  have ht := b.pos (l+1)
  have hσ := div_pos ht (sq_pos_of_pos hn)
  let σ := t/n^2
  let w := Real.sqrt t
  let E := p.over (2*w)
  let U := smoothAt b hn l
  let v : UnitTorusL2 := (MemLp.indicator (p.over_measurable (2*w)) (Lp.memLp u)).toLp _
  have hv : ⇑v =ᵐ[ν₀] E.indicator u :=
    (MemLp.indicator (p.over_measurable (2*w)) (Lp.memLp u)).coeFn_toLp
  have hh : ‖v‖^2 ≤ p.total u (2*w) := by
    rw [← complexL2_integral_norm_sq]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (p.over_bound (2*w) u)
    filter_upwards [hv] with y hy
    change ‖v y‖^2 = E.indicator _ y
    rw [hy]
    by_cases he : y ∈ E <;> simp [he]
  have hu := torusHeatKernel_bounded (L:=1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z)) (u-v)
  have hz : ∀ᵐ x ∂ν₀, x ∈ activeUnion F G l → U u x = U v x := by
    filter_upwards [he,Lp.coeFn_sub (U u) (U v)] with x hx h' hact
    have hx' : U (u-v) x = 0 := by
      change U (u-v) x = _ at hx
      rw [hx,boundedIntegralKernelFn]
      apply integral_eq_zero_of_ae
      filter_upwards [hv,Lp.coeFn_sub u v] with y hy hy'
      rw [Pi.zero_apply]
      rcases le_or_gt (w/10) (dist x y) with hd|hd
      · rw [Screen.CutHeat.kernel,χ_outer ht x y hd,Complex.ofReal_zero,zero_mul,zero_mul]
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (h hact)
      have hi : y ∈ E := by
        refine mem_iUnion₂.mpr ⟨j,hj,Metric.mem_closedBall.mpr ((dist_triangle y x _).trans ?_)⟩
        rw [dist_comm y x]
        linarith only [hd,Metric.mem_closedBall.mp hxj,Real.sqrt_nonneg t]
      rw [hy',Pi.sub_apply,hy,indicator_of_mem hi,sub_self,mul_zero]
    rw [map_sub,h',Pi.sub_apply,sub_eq_zero] at hx'
    exact hx'
  refine le_trans (le_of_eq ?_) ((charge_le F G l (U v)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (smoothAt_contract i b hn l))) 2).trans hh))
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases ha : x ∈ activeUnion F G l
  · rw [indicator_of_mem ha,indicator_of_mem ha,hx ha]
  rw [indicator_of_not_mem ha,indicator_of_not_mem ha]

end Patch

theorem cheap (u v : UnitTorusL2) :
    charge F G l (smoothAt b hn l u) ≤ 2*‖u-v‖^2 + 2*charge F G l (smoothAt b hn l v) := by
  let U := smoothAt b hn l
  have h := (pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm (u-v)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (smoothAt_contract i b hn l))) 2)
  rw [map_sub] at h
  have hE := measurable_union F G l
  have hi := square_int (U u-U v)
  have hj := (square_int (U v)).indicator hE
  refine (integral_mono_ae ((square_int _).indicator hE)
    ((hi.const_mul 2).add (hj.const_mul 2)) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (U u) (U v)] with x hx
    simp only [Pi.add_apply,hx,Pi.sub_apply]
    by_cases ha : x ∈ activeUnion F G l
    · rw [indicator_of_mem ha,indicator_of_mem ha]
      have h₀ : ‖U u x‖ ≤ ‖U u x-U v x‖+‖U v x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (U u x-U v x) (U v x)
      change ‖U u x‖^2 ≤ _
      linarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2,sq_nonneg (‖U u x-U v x‖-‖U v x‖)]
    rw [indicator_of_not_mem ha,indicator_of_not_mem ha]
    positivity
  rw [integral_add' (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,complexL2_integral_norm_sq]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl

end Critical.Shield.Rings
