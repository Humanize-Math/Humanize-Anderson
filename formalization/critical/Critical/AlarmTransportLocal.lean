import Critical.AlarmTransportJoin
import Critical.AlarmTransportScale

/-! Local conditions on the source scale. No target-dependent estimate,
integrated differential equation or derivative of a random kernel is
needed. The heat gain, propagation of jumps and flow are derived. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)


local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0

def pairCorrection (j : ℕ) :=
  Mass.jumpCost r.logRadius (r.pairKernel (r.logRadius (j+1))) j

def cubicCorrection (j : ℕ) :=
  Mass.jumpCost r.logRadius (r.cubicKernel (r.logRadius (j+1))) j / radiusTime (r.logRadius (j+1))

structure LocalMoments (H : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt N ∧ |r.profile j x| ≤ H/Real.sqrt N
  seed₂ : LocalizedCost x₀ (H/Real.sqrt N) (r.pairKernel x₀ 0 x₀)
  seed₃ : volumeCost (r.cubicKernel x₀ 0 x₀) ≤ radiusTime x₀ * (H/N)
  changes₂ : (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ H/N
  changes₃ : (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ H/N/N
  smooth₂ : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    LocalizedCost x (H/N) (r.pairInsertion j x x)
  smooth₃ : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    volumeCost (r.cubicInsertion j x x) ≤
      radiusTime x * (H/N/N + H/N * Real.exp (-(x-x₀)))

theorem correction_costs (h : v.p.Origin W φ L B) {l : ℕ} (hl : l < r.k)
    {y : ℝ} (hy : r.logRadius (l+1) ≤ y) :
    Mass.jumpCost r.logRadius (r.pairKernel y) l ≤ r.pairCorrection l ∧
    Mass.jumpCost r.logRadius (r.cubicKernel y) l ≤ radiusTime y * r.cubicCorrection l := by
  let x := r.logRadius (l+1)
  have he := (r.project_same h hl (r.outgoing hl) y).2 (x := x)
  have hf := (r.project_same h hl.le (r.incoming hl) y).2 (x := x)
  constructor
  · exact spread_l1 (F := fun u => r.pairKernel u (l+1) x - r.pairKernel u l x) hy
      (fun hw => by rw [map_sub,(he hw).1,(hf hw).1])
  · have hu := spread_l1 (F := fun u => r.cubicKernel u (l+1) x - r.cubicKernel u l x) hy
      (fun hw => by rw [map_sub,(he hw).2,(hf hw).2])
    refine hu.trans ?_
    have ht : radiusTime x ≤ radiusTime y :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hy) _
    unfold cubicCorrection
    rw [← mul_div_assoc,le_div_iff₀ (Mass.pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right ht (volumeCost_pos _)

theorem LocalMoments.transported {r : v.Retained} {H : ℝ} (d : r.LocalMoments H)
    (h : v.p.Origin W φ L B) : r.Transported (15368*H) := by
  have hh := d.positive
  have hp := v.p.i.length_pos
  have hu : H ≤ 15368*H := by linarith only [hh]
  have h₁ := div_le_div_of_nonneg_right hu hp.le
  have h₂ := div_le_div_of_nonneg_right h₁ hp.le
  have h₃ := div_le_div_of_nonneg_right hu (Real.sqrt_nonneg N)
  have ho {l j : ℕ} (ht : l ≤ j) (hj : j ≤ r.k) : r.logRadius l ≤ r.logRadius j := by
    induction ht with
    | refl => exact le_rfl
    | @step i _ ih =>
      exact (ih (Nat.le_of_succ_le hj)).trans (r.ordered i (Nat.le_of_succ_le hj))
  have hm {l j : ℕ} (hl : l ∈ Finset.range j) (hj : j ≤ r.k)
      {y : ℝ} (hy : y ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :=
    let ht := Finset.mem_range.mp hl
    have hw : r.logRadius (l+1) ≤ r.logRadius j := ho ht hj
    r.correction_costs h (ht.trans_le hj) (hw.trans hy.1)
  refine ⟨by positivity,fun j hj x hx => ⟨((d.crude j hj x hx).1.trans h₃),
    (d.crude j hj x hx).2.trans h₃⟩,?_⟩
  constructor
  · intro y hy _
    have ht := r.project_same h (Nat.zero_le _) r.start_left
    have he := LocalizedCost.gain (F := fun u => r.pairKernel u 0 (r.logRadius 0))
      d.seed₂ hy (ht _).1 (fun hw => ((ht y).2 hw).1)
    rw [mul_div_assoc,neg_sub]
    exact he
  · intro y hy _
    refine (spread_l1 (F := fun u => r.cubicKernel u 0 (r.logRadius 0)) hy
      (fun hw => ((r.project_same h (Nat.zero_le _) r.start_left y).2 hw).2)).trans ?_
    exact d.seed₃.trans (mul_le_mul_of_nonneg_left h₁ (Mass.pos _).le)
  · intro j hj y hy
    refine (Finset.sum_le_sum (fun _ hl => (hm hl hj hy).1)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) ?_).trans
      (d.changes₂.trans h₁)
    exact fun _ _ _ => volumeCost_pos _
  · intro j hj y hy
    refine (Finset.sum_le_sum (fun _ hl => (hm hl hj hy).2)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Mass.pos _).le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) ?_).trans
      (d.changes₃.trans h₂)
    exact fun _ _ _ => div_nonneg (volumeCost_pos _) (Mass.pos _).le
  · exact fun y _ hj => (r.projected_flow h hj y).1
  · exact fun y _ hj => (r.projected_flow h hj y).2.1
  · intro y _ j hj x hx hxy
    refine ⟨_,((r.projected_flow h hj y).2.2 x hx).1,?_⟩
    rw [mul_div_assoc]
    exact LocalizedCost.gain (F := r.pairInsertion j x) (d.smooth₂ _ hj _ hx) hxy
      (r.insertion_same h hj hx _).1 (fun hw => ((r.insertion_same h hj hx y).2 hw).1)
  · intro y _ j hj x hx hxy
    refine ⟨_,((r.projected_flow h hj y).2.2 x hx).2,?_⟩
    refine (spread_l1 (F := r.cubicInsertion j x) hxy
      (fun hw => ((r.insertion_same h hj hx y).2 hw).2)).trans ((d.smooth₃ _ hj _ hx).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)) (Mass.pos _).le

end Visit.Retained

theorem Anchors.of_local {step : ∀ n, (b n).Retained}
    (hl : Tendsto (length b) atTop atTop) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop,
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).LocalMoments (e n)) : Anchors W φ L B step := by
  have hv := he.const_mul 15368
  rw [mul_zero] at hv
  refine Anchors.of_transport hl A hv ?_
  filter_upwards [hc] with n hn
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.transported hc.origin⟩

end Critical.Shield.Alarm
