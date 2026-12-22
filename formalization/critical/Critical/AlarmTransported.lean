import Critical.AlarmAnchored
import Critical.AlarmTransportSlot
import Critical.AlarmTransportFlow

/-! Transporting the two projected source kernels suffices for the
anchored estimates at all points of a retained prefix. The provisional
variance constraint is unnecessary here. -/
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


def pairKernel : ProjectionFamily := fun y j x =>
  twoAt (law P : Measure (Space Ω)) (r.field j x) (r.profile j x) y

def cubicKernel : ProjectionFamily := fun y j x =>
  threeAt (law P : Measure (Space Ω)) (r.field j x) v.p.a (r.profile j x) x y

structure Transported (H : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt v.p.i.length ∧
    |r.profile j x| ≤ H/Real.sqrt v.p.i.length
  kernels : FlowCost r.k r.logRadius r.pairKernel r.cubicKernel H v.p.i.length

namespace Transported
variable {r : v.Retained} {H : ℝ} (d : r.Transported H)

local notation "N" => v.p.i.length

include d in
theorem anchored (h : v.p.Origin W φ L B) (hN : 1 ≤ N) (hu : H ≤ 1) :
    r.Anchored (10*H) := by
  have hh := d.positive
  have hp := v.p.i.length_pos
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have h₁ := div_nonneg hh hp.le
  have h₂ := div_nonneg hh (Real.sqrt_nonneg N)
  have h₃ := div_nonneg h₁ hp.le
  have h₄ : H/N ≤ H/Real.sqrt N :=
    div_le_div_of_nonneg_left hh (Real.sqrt_pos.mpr hp) (by nlinarith only [Real.sq_sqrt hp.le,hs])
  have h₅ : H/Real.sqrt N ≤ H := div_le_self hh hs
  obtain ⟨G,hG,hsym⟩ : ∃ G : KineticMatrix, matrixCube G (1/8) ∧ v.p.a.ω = matrixSymbol G := by
    obtain ⟨_,_,_,_,G,hG,_,_,_,_,_,_,_,he⟩ := h
    exact ⟨G,hG,by rw [he]; rfl⟩
  have he {j : ℕ} (hj : j ≤ r.k) {y : ℝ}
      (hy : y ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      Real.exp (-(y-r.logRadius 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (sub_nonneg.mpr (FlowCost.window r.ordered hj hy).1))
  constructor
  · intro j hj x hx
    obtain ⟨ha,hb⟩ := d.crude j hj x hx
    have hu₂ := d.kernels.two r.ordered hh hp hj hx
    rw [mul_div_assoc]
    constructor
    · linarith only [ha,h₂]
    · refine (volumeCost_shift _ ((r.profile j x:ℂ) • Mass.diagonal x)).trans ?_
      rw [volumeCost_smul,diagonal_cost,mul_one,Complex.norm_real,Real.norm_eq_abs]
      change |r.profile j x| + volumeCost (r.pairKernel x j x) ≤ _
      linarith only [hu₂,hb,h₄,h₂,mul_le_of_le_one_right h₂ (he hj hx)]
  · intro j hj x hx
    have hb := (d.crude j hj _ hx).2
    have hv := d.kernels.three r.ordered hh hp hj hx
    have hb' : (r.profile j x)^2 ≤ H/N := by
      have hw := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs,div_pow,Real.sq_sqrt hp.le] at hw
      exact hw.trans (div_le_div_of_nonneg_right (pow_le_of_le_one hh hu (by decide)) hp.le)
    refine (volumeCost_shift _ (((r.profile j x^2:ℝ):ℂ) • slot v.p.a x x)).trans ?_
    rw [volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    change (r.profile j x)^2 * volumeCost (slot v.p.a x x) + volumeCost (r.cubicKernel x j x) ≤ _
    rw [mul_div_assoc 10 H]
    have ht := Mass.pos x
    have hc := mul_le_mul hb' (slot_cost v.p.a hG hsym x x) (volumeCost_pos _) h₁
    linarith only [hc,hv,mul_le_mul_of_nonneg_left (div_le_self h₁ hN) ht.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h₁ (he hj hx)) ht.le]
  · intro j hj x hx
    change volumeCost (r.pairKernel x j x) ≤ _
    rw [mul_div_assoc 10 H]
    linarith only [d.kernels.two r.ordered hh hp hj hx,h₁,
      mul_le_mul_of_nonneg_right h₅ (Real.exp_pos (-(x-r.logRadius 0))).le,
      mul_nonneg hh (Real.exp_pos (-(x-r.logRadius 0))).le]
  · intro j hj x hx _
    change volumeCost (r.cubicKernel x j x) ≤ _
    refine (d.kernels.three r.ordered hh hp hj hx).trans
      (mul_le_mul_of_nonneg_left ?_ (Mass.pos _).le)
    unfold allowance
    rw [mul_div_assoc 10 H,mul_div_assoc 10 (H/_)]
    linarith only [h₃,mul_nonneg h₁ (Real.exp_pos (-(x-r.logRadius 0))).le,
      mul_nonneg h₁ (Real.exp_pos (-(r.logRadius (r.k+1)-x))).le]

end Transported
end Visit.Retained

theorem Anchors.of_transport {step : ∀ n, (b n).Retained}
    (hl : Tendsto (length b) atTop atTop) (A : ℝ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop,
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Transported (e n)) : Anchors W φ L B step := by
  have hv := he.const_mul 10
  rw [mul_zero] at hv
  refine ⟨A,_,hv,?_⟩
  filter_upwards [hc,hl.eventually (eventually_ge_atTop 1),
    he.eventually (ge_mem_nhds zero_lt_one)] with n hn hr hu
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,hn.2.anchored hc.origin hr hu⟩

end Critical.Shield.Alarm
