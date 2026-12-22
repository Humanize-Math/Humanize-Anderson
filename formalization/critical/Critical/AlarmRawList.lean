import Critical.AlarmRawWindow

/-! A single countable list of compact profile products suffices.
All finite combinations satisfy the exact Gaussian norm constraint
before any limit is taken. -/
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


namespace Direct

structure List where
  probe : ℕ → RareWeakPDETest
  dense : DenseRange (fun i => (probe i).asLp)

theorem exists_list : Nonempty List := by
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  have hd : Dense (Set.range RareWeakPDETest.asLp) := denseRange_rareWeakPDETest_asLp
  obtain ⟨s,hs,hc,hd⟩ := hd.exists_countable_dense_subset
  obtain ⟨k,hk⟩ := hc.exists_eq_range hd.nonempty
  have hh (i : ℕ) : ∃ f : RareWeakPDETest, f.asLp = k i := hs (hk.symm ▸ Set.mem_range_self i)
  choose g hg using hh
  refine ⟨⟨g,?_⟩⟩
  have h : (fun i => (g i).asLp) = k := funext hg
  rw [h]
  exact show Dense (Set.range k) from hk ▸ hd

def prod (k g : RareWeakPDETest) : RareWeakPDETest :=
  ⟨k.value*g.value,k.smooth.mul g.smooth,k.compact.mul_right⟩

namespace List
variable (d : List)

def pair (n : ℕ) := prod (d.probe (Nat.unpair n).1) (d.probe (Nat.unpair n).2)

def test (i : ℕ) := (d.pair i).asLp

def ψ (w : ℕ → Window) (n i : ℕ) := (w n).testC (d.pair i)

theorem size {w : ℕ → Window} (hp : Tendsto (fun n => (w n).L) atTop atTop)
    (s : Finset ℕ) (u : s → ℚ) :
    ∀ᶠ n in atTop,
      ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (∑ j : s, (u j : ℝ) • d.ψ w n j)‖ ≤
        ‖∑ j : s, (u j : ℝ) • d.test j‖ := by
  have he : ∀ᶠ n in atTop, ∀ j : s, tsupport (d.pair j).value ⊆ rareCenteredOpenCell (w n).L :=
    eventually_all.mpr fun j => eventually_support_subset_rareCenteredOpenCell hp (d.pair j)
  filter_upwards [he] with n hn
  let R := Complex.reCLM.compLpL 2 (volume : Measure UnitTorus)
  let f := ∑ j : s, (u j : ℝ) • d.test j
  have he : ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ
      (∑ j : s, (u j : ℝ) • d.ψ w n j) = R ((w n).view.adjoint f) := by
    simp only [f,map_sum,map_smul]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg ((u j:ℝ) • ·) ((w n).testC_L2 _ (hn j))
  rw [he]
  refine ((Complex.reCLM.norm_compLp_le _).trans ?_)
  have hr : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one
    (fun z => (Complex.abs_re_le_norm z).trans_eq (one_mul _).symm)
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans ((w n).lift_norm f)

end List
end Direct
end Critical.Shield.Alarm
