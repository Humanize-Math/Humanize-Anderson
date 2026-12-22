import Critical.LocalRefreshIntegral
import Critical.LocalRefreshExterior

/-! The reference resolvent under the full Bernoulli mixture has the
actual unconditional law, independent of the activation event. Its
difference from either forced state vanishes on the exterior. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem measurableJoint {k : ℕ} {Z Y : Type}
    [MeasurableSpace Z] [MeasurableSpace Y]
    {f : Cells.Mask k → Z → Y} (hf : ∀ x, Measurable (f x)) :
    Measurable (Function.uncurry f) := by
  intro s hs
  have he : Function.uncurry f ⁻¹' s =
      ⋃ x : Cells.Mask k, {x} ×ˢ (f x ⁻¹' s) := by
    ext z
    simp [Function.uncurry]
  rw [he]
  exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hf x hs)

private theorem mixture {k : ℕ} {Z : Type} [MeasurableSpace Z]
    (μ : Measure Z) (t : ℝ) {S : Set (Cells.Mask k × Z)} (hS : MeasurableSet S) :
    mix μ k t S =
      ∑ x : Cells.Mask k, ENNReal.ofReal (Cells.weight x t) * μ (Prod.mk x ⁻¹' S) := by
  rw [mix,Measure.finset_sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : Measurable (Prod.mk x : Z → Cells.Mask k × Z) := measurable_const.prodMk measurable_id
  rw [Measure.smul_apply,Measure.map_apply h hS,smul_eq_mul]

private theorem mixture_map {k : ℕ} {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} (t : ℝ)
    {f : Cells.Mask k → X → Z} {g : Cells.Mask k → Y → Z}
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x))
    (h : ∀ x, μ.map (f x) = ν.map (g x)) :
    (mix μ k t).map (Function.uncurry f) = (mix ν k t).map (Function.uncurry g) := by
  ext s hs
  rw [Measure.map_apply (measurableJoint hf) hs,Measure.map_apply (measurableJoint hg) hs,
    mixture μ t (hs.preimage (measurableJoint hf)),mixture ν t (hs.preimage (measurableJoint hg))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ * μ (f x ⁻¹' s) = _ * ν (g x ⁻¹' s)
  rw [← Measure.map_apply (hf x) hs,← Measure.map_apply (hg x) hs,h]

private theorem mixture_indep {k : ℕ} {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f : X → Y} {g : Cells.Mask k → X → Z}
    (hf : Measurable f) (hg : ∀ x, Measurable (g x))
    (h : ∀ x, IndepFun f (g x) μ) :
    IndepFun (f ∘ Prod.snd) (Function.uncurry g) (mix μ k t) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s u hs hu
  have ha := hs.preimage (hf.comp (measurable_snd : Measurable (Prod.snd : Cells.Mask k × X → X)))
  have hb := hu.preimage (measurableJoint hg)
  have he : mix μ k t ((f ∘ Prod.snd) ⁻¹' s) = μ (f ⁻¹' s) := by
    rw [mixture μ t ha]
    change (∑ x : Cells.Mask k, ENNReal.ofReal (Cells.weight x t) * μ (f ⁻¹' s)) = _
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun x _ => Cells.weight_nonneg x ht),
      Cells.total,ENNReal.ofReal_one,one_mul]
  rw [mixture μ t (ha.inter hb),he,mixture μ t hb,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ * μ (f ⁻¹' s ∩ g x ⁻¹' u) = μ (f ⁻¹' s) * (_ * μ (g x ⁻¹' u))
  rw [(h x).measure_inter_preimage_eq_mul s u hs hu,mul_left_comm]

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def referenceR (x : Cells.Mask (r.tiles j).n) :=
  ((m.staged i r B c d a hn j j).sample x).damped ∘ (m.raw W φ i r j ∘ Prod.fst : Twin Ω → Tape j)

theorem measurable_referenceR (x : Cells.Mask (r.tiles j).n) :
    Measurable (m.referenceR W φ i r B c d a hn j x) :=
  (Sample.damped_measurable _).comp ((m.raw_measurable W φ i r j).comp measurable_fst)

/-- Full law, including the independent Bernoulli coordinate and its
degenerate parameters. No conditioning or choice of cell appears. -/
theorem referenceR_law (p₀ : ℝ) :
    (mix (twin P) (r.tiles j).n p₀).map (Function.uncurry (m.referenceR W φ i r B c d a hn j)) =
      (mix (supply P) (r.tiles j).n p₀).map
        (Function.uncurry (fun x => ((m.live W φ i r B c d a hn j).sample x).damped)) := by
  refine mixture_map _ (m.measurable_referenceR W φ i r B c d a hn j)
    (fun _ => Sample.damped_measurable _) ?_
  intro x
  rw [referenceR,← Measure.map_map (Sample.damped_measurable _)
    ((m.raw_measurable W φ i r j).comp measurable_fst),m.reference_law,
    Measure.map_map (Sample.damped_measurable _) (m.data_measurable W φ i r j)]
  exact congrArg (Measure.map · (supply P)) (funext fun u =>
    m.same_damped W φ i r B c d a hn j u x)

theorem referenceR_independent (hn' : 1 ≤ n) (hj : j < r.k) (t : Fin (r.tiles j).n)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0:ℝ) 1) :
    IndepFun (((m.alarmSet W φ i r B c d a hn j t).indicator (fun _ => (1:ℝ))) ∘ Prod.snd)
      (Function.uncurry (m.referenceR W φ i r B c d a hn j)) (mix (twin P) (r.tiles j).n p₀) := by
  refine mixture_indep hp₀ (measurable_const.indicator
    (m.alarmSet_measurable W φ i r B c d a hn j t))
    (m.measurable_referenceR W φ i r B c d a hn j) ?_
  intro x
  exact (m.alarmSet_independent W φ i r B c d a hn j t hn' hj).comp measurable_id
    ((m.staged i r B c d a hn j j).sample x).damped_measurable

/-- Support in the product of a ball with itself. Testing either
variable outside the same ball gives zero. -/
theorem reference_support {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) (hn' : 1 ≤ n)
    (r : Mesh s N (micro L B i)) (hj : j < r.k) (t : Fin (r.tiles j).n) :
    let l := m.staged i r B c d a hn j j
    let Z := fun f : UnitTorusL2 => ∀ᵐ z ∂(volume : Measure UnitTorus),
      dist z ((r.tiles j).center t) ≤ m.separation φ L B * n * Real.sqrt (r.t (j+1)) → f z = 0
    ∀ᵐ p ∂twin P, ∀ X : Cells.Mask (r.tiles j).n, ∀ γ : Bool, ∀ f g : UnitTorusL2,
      Z f ∨ Z g →
      ⟪f,((l.sample X).V (m.raw W φ i r j p.1) -
        (l.sample (Function.update X t γ)).V (m.refresh W φ i r j t n p)) g⟫_ℂ = 0 := by
  intro l Z
  filter_upwards [m.refresh_exterior W φ i r B c d a hn j hn' hj t
    (m.separation_bound φ i r hl hb hn' j hj)] with p hp X γ f g h
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  apply sub_eq_zero.mpr
  rcases h with hf|hg
  · rw [← (l.sample X).symm,← (l.sample (Function.update X t γ)).symm,hp X γ f hf]
  · rw [hp X γ g hg]

end Method
end Critical.Shield
