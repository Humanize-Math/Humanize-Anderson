import Critical.AlarmMaskChartLift

/-! Compact approximate identities may have arbitrarily small
Lipschitz constant, also on the rescaled physical tori. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

open Metric
open scoped NNReal

namespace Lens

theorem contract (c : Lens) (f : EuclideanRealL2) : ‖c.act f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [c.action f] with x hx
  rw [hx,norm_mul,Real.norm_of_nonneg (c.range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (c.range x).2

def Flat (c : Lens) (r : ℝ) : Prop :=
  ∀ x y, |c.cut x - c.cut y| ≤ r * dist x y

theorem approximate (f : EuclideanRealL2) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ c : Lens, c.Flat r ∧ ‖f-c.act f‖ ≤ ε := by
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f (half_pos he)
  rw [dist_eq_norm] at hk
  let s := insert (0 : Coordinates 4) (tsupport k.value)
  have hs : IsCompact s := k.compact.isCompact.insert _
  have hn : s.Nonempty := Set.insert_nonempty _ _
  let c := cone hs hn hr
  have hc : c.act k.asLp = k.asLp := by
    apply Lp.ext
    filter_upwards [c.action k.asLp,(MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value)]
      with x hx hy
    change k.asLp x = k.value x at hy
    rw [hx,hy]
    by_cases hz : k.value x = 0
    · rw [hz,mul_zero]
    · have h : x ∈ s := Set.mem_insert_of_mem _ (subset_tsupport k.value hz)
      rw [show c.cut x = 1 from cone_one hs hn hr h,one_mul]
  refine ⟨c,?_,?_⟩
  · intro x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have hi := (lipschitz_infDist_pt s).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at hi
    rw [show (1-r*infDist x s)-(1-r*infDist y s) = -(r*(infDist x s-infDist y s)) by ring,
      abs_neg,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hi hr.le
  · rw [show f-c.act f = f-k.asLp - c.act (f-k.asLp) by rw [map_sub,hc]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl (c.contract _)).trans (by linarith))

variable {r t : ℝ} {c : Lens}

private theorem flat_forward (hc : c.Flat r) (hr : 0 < r) (ht : 0 < t)
    (hw : t*(c.width+1/r) < 1/2) (z u v : UnitTorus) :
    c.cut (coord t z u)-c.cut (coord t z v) ≤ r/t * dist u v := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  by_cases hu : c.cut (coord t z u) = 0
  · rw [hu]
    exact (sub_nonpos.mpr (c.range _).1).trans (by positivity)
  rcases le_total (dist u v / t) (1/r) with hp|hp
  · have hh : t*(‖coord t z u‖+dist u v/t) < 1/2 :=
      (mul_le_mul_of_nonneg_left (add_le_add (c.extent hu) hp) ht.le).trans_lt hw
    have hd : dist (coord t z u) (coord t z v) ≤ dist u v/t :=
      (rareRoughCellProjection_dist_le_iff ht z v _ hh).mp
        (by rw [project z ht,mul_div_cancel₀ _ ht.ne'])
    exact (le_abs_self _).trans ((hc _ _).trans (mul_le_mul_of_nonneg_left hd hr.le))
  · exact ((sub_le_self _ (c.range _).1).trans (c.range _).2).trans
      ((mul_div_cancel₀ 1 hr.ne').symm.le.trans (mul_le_mul_of_nonneg_left hp hr.le))

theorem Flat.physical (hc : c.Flat r) (hr : 0 < r) (ht : 0 < t)
    (hw : t*(c.width+1/r) < 1/2) (z u v : UnitTorus) :
    |c.onTorus t z u - c.onTorus t z v| ≤ r/t * dist u v := by
  unfold onTorus
  split
  · exact abs_sub_le_iff.mpr ⟨flat_forward hc hr ht hw z u v,
      by rw [dist_comm u v]; exact flat_forward hc hr ht hw z v u⟩
  · simp only [ContinuousMap.zero_apply,sub_zero,abs_zero]
    exact mul_nonneg (div_pos hr ht).le dist_nonneg

end Lens
end Critical.Shield.Alarm
