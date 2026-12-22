import Critical.AlarmMaskBounded
import Critical.AlarmMaskSolution

/-! When only finitely many insertion sites are relevant across a
whole family, truncating before all of them is exact. -/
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


namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J)

include hr hj

theorem finite_cost (b : Sparse W v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (k : RareWeakPDETest) :
    ∃ r : ℕ → ℝ, Summable r ∧
      ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a true k i p‖ ≤ r i := by
  let C (i : ℕ) := Real.sqrt q.setup.M/(shrink q*shrink q^(d+i))
  let D := (10*q.setup.δ)⁻¹*‖f‖
  let r (i : ℕ) := if i < J then C i*‖k.asLp‖ * (C i*D) else 0
  have hs : Summable r := summable_of_ne_finset_zero (s := Finset.range J)
    (fun i hi => if_neg (mt Finset.mem_range.mpr hi))
  refine ⟨r,hs,?_⟩
  filter_upwards [iterated_second.eventually hj,(x.rawMobile d a).size] with p hp ha i _
  rw [x.cost_half d f a true hr b]
  let T := (v p.2).half W (b.regular p.2) (z p.2) (d+i)
  by_cases hi : i < J
  · have hb : ‖T‖ ≤ C i := (v p.2).half_norm _ _ _
    have hc : ‖x.distorted d a true p k.asLp‖ ≤ ‖k.asLp‖ :=
      ((x.distorted d a true p).le_of_opNorm_le ha _).trans_eq (one_mul _)
    have hh := (norm_nonneg _).trans hb
    rw [show r i = _ from if_pos hi]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((T.le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left hc hh))
      ((T.le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left (x.bound d f p.2) hh))
      (norm_nonneg _) (mul_nonneg hh (norm_nonneg _))
  · have he : ¬ d+i < (v p.2).j := fun h =>
      hi ((Nat.le_add_left _ _).trans_lt (h.trans_le hp))
    rw [(v p.2).half_empty _ he]
    simp [r,hi]

def direct (hr : ∀ n, (v n).p.Origin W φ L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J) (hg : Matrices v) (b : Sparse W v z) (d : ℕ) (f h : EuclideanRealL2)
    (a : TestingScale (windows v z)) (hs : a.frozen)
    (hp : ∀ k, Tendsto (x.bulk d f a true k) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*(x.R d f) y))) :
    x.Moving d f a true h where
  toMobile := x.rawMobile d a
  strong := x.raw_strong hr hj hg a d f hs
  potential := hp
  defect := by
    intro k
    refine tendsto_const_nhds.congr' (.of_forall fun p => ?_)
    dsimp only
    simp only [loss,moved,Track.adjusted,if_true,sub_self,inner_zero_left,Complex.zero_re]
  bound := x.finite_cost hr hj b d f a

end Series
end Critical.Shield.Alarm
