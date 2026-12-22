import Critical.AlarmLocalCover
import Critical.AlarmPlateLimit

/-! Compactly supported tests of nonzero weight can detect only
actual nonzero masks. The cell bound holds also along any finer
nontrivial filter, e.g. a common ultrafilter for all weak limits. -/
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


variable {l : Filter (ℕ × ℕ)} [NeBot l]

def Sees (b : Sparse W v z) (l : Filter (ℕ × ℕ)) (i : ℕ) (u : EuclideanRealL2) : Prop :=
  ∀ c : Lens, c.act u ≠ 0 → ∀ᶠ p in l,
    ∃ x, c.cut x ≠ 0 ∧ (v p.2).plate W (b.regular p.2) (z p.2) i x ≠ 0

namespace Sparse

theorem limits (b : Sparse W v z) (hl : l ≤ rareIteratedLimit) :
    ∃ N : ℕ, ∀ (i : ℕ) (u : EuclideanRealL2), Sees b l i u →
      ∃ c : Fin N → Coordinates 4, ∀ᵐ x ∂volume, u x ≠ 0 →
        ∃ j, dist x (c j) ≤ 4*shrink q^i := by
  obtain ⟨K,hK⟩ := b.bounded
  have hs := iterated_second.mono_left hl
  refine ⟨⌈K⌉₊,fun i u hu => ?_⟩
  let F n := (v n).locations W (b.regular n) (z n) i
  let S n := if i < (v n).j then F n else ∅
  have ha := shrink_pos q
  refine cover_source (l:=l) (pow_pos ha i) _ (S ∘ Prod.snd) u ?_ ?_
  · filter_upwards [hs.eventually hK] with p hn
    dsimp only [Function.comp_apply,S]
    split
    · rename_i hi
      apply Finset.card_image_le.trans
      exact_mod_cast (hn _ ((v p.2).prev_lt hi)).trans (Nat.le_ceil K)
    · simp
  intro c hc
  obtain ⟨R,hR⟩ := c.compact.isCompact.isBounded.subset_closedBall 0
  have ht := b.small.mul_const (R+shrink q^i)
  rw [zero_mul] at ht
  filter_upwards [hu c hc,hs.eventually (b.large.eventually
    (eventually_gt_atTop (R/(shrink q*shrink q^i)+1))),
    hs.eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with p hp hm hh
  obtain ⟨x,hx,hx'⟩ := hp
  have hb : ‖x‖ ≤ R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hR (subset_tsupport c.cut hx)
  refine ⟨x,hx,?_⟩
  dsimp only [Function.comp_apply,S]
  rw [if_pos ((v p.2).plate_active (b.regular p.2) hx').1]
  exact (v p.2).plate_near (b.regular p.2) hx'
    ((add_le_add_right (div_le_div_of_nonneg_right hb (by positivity)) 1).trans_lt hm)
    ((mul_le_mul_of_nonneg_left (add_le_add_right hb _) (v p.2).radius_pos.le).trans_lt hh)

end Sparse

namespace LocalOrder
variable {u y : EuclideanRealL2} {C : ℝ} (ho : LocalOrder u y C)

include ho in
theorem supported {N : ℕ} (a : Fin N → Coordinates 4) (r : ℝ)
    (hs : ∀ᵐ x ∂volume, y x ≠ 0 → ∃ j, dist x (a j) ≤ r) :
    ∃ B : Coordinates 4 → ℝ, Measurable B ∧ (∀ x, B x ∈ Set.Icc (0:ℝ) C) ∧
      (∀ x, B x ≠ 0 → ∃ j, dist x (a j) ≤ r) ∧
      (∀ᵐ x ∂volume, B x*u x = y x) := by
  let S := ⋃ j, Metric.closedBall (a j) r
  have hm : MeasurableSet S := MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet
  refine ⟨S.indicator (ratio u y C),(measurable u y C).indicator hm,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact ho.range x
    · rw [Set.indicator_of_not_mem hx]
      exact ⟨le_rfl,ho.nonnegative⟩
  · intro x hx
    have he : x ∈ S := by_contradiction fun hn => hx (Set.indicator_of_not_mem hn _)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
    exact ⟨j,hj⟩
  · filter_upwards [ho.apply,hs] with x hx hy
    by_cases hh : x ∈ S
    · rwa [Set.indicator_of_mem hh]
    · have h₀ : y x = 0 := by_contra fun he => hh (Set.mem_iUnion.mpr (hy he))
      rw [Set.indicator_of_not_mem hh,zero_mul,h₀]

end LocalOrder
end Critical.Shield.Alarm
