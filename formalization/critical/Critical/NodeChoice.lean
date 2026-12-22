import Critical.Budget
import Critical.NodeScales

/-!
# Choosing both damping grids after the comparison scales

The stopping exponent β has already been chosen in the comparison
argument. The damping exponent and the finite difference order can
then be fixed independently of the cutoff. The constant in front of
the node estimates can be increased without changing any exponent.
-/
noncomputable section
namespace Critical.Readout
open Filter Topology
set_option maxHeartbeats 550000

structure Choice {c : ℝ} (s : Schedule c) (r : Rates s.budget) : Prop where
  time : r.t = Critical.Budget.tau s.b
  damping : 40*s.ι < (s.β/10)/4
  order : 8*s.β < ((s.n:ℝ)-1)*s.ι
  lift : r.η + 10*s.ι < s.β/10

namespace Choice
variable {c κ t B : ℝ} {s : Schedule c} {r : Rates s.budget}

/-- Select the damping scale and the order once, before choosing B. -/
theorem uniform (p : Critical.Budget.Scales c κ t) :
    ∃ s : Schedule c, s.b = p.b ∧ s.β = p.β ∧
      ∀ B : ℝ, 1 ≤ B → ∃ r : Rates s.budget, r.B = B ∧ Choice s r := by
  have hb := p.intermediate.1
  have hc : 100*p.b < c/2 := (lt_min_iff.mp (lt_min_iff.mp p.intermediate.2).2).1
  have hβ := p.stopping.1
  have hs := p.stopping.2.1
  have hβb : p.β < p.b := by
    unfold Critical.Budget.tau at hs
    linarith only [hs,hb]
  let ι := p.β/2000
  have hi : 0 < ι := by unfold ι; positivity
  have hd : ι < p.β := by unfold ι; linarith only [hβ]
  have hm : 16*p.b + 4*p.β + 4*ι < c/2 := by linarith only [hc,hb,hβb,hd]
  obtain ⟨n,hn⟩ := exists_nat_gt (8*p.β/ι + 1)
  have ho : 8*p.β < ((n:ℝ)-1)*ι :=
    (div_lt_iff₀ hi).mp (by linarith only [hn])
  let s : Schedule c := ⟨n,p.b,p.β,ι,hi,hd,hβb,hm⟩
  refine ⟨s,rfl,rfl,?_⟩
  intro B hB
  have ht : 8*p.β < Critical.Budget.tau p.b/2 := by linarith only [hs,hβ]
  have hk : 2*p.β < ((n:ℝ)-1)*ι := by linarith only [hβ,ho]
  let r : Rates s.budget :=
    ⟨B,Critical.Budget.tau p.b,p.β/40,zero_le_one.trans hB,by positivity,ht,hk⟩
  refine ⟨r,rfl,rfl,?_,ho,?_⟩
  · change 40*(p.β/2000) < (p.β/10)/4
    linarith only [hβ]
  · change p.β/40 + 10*(p.β/2000) < p.β/10
    linarith only [hβ]

theorem choose (p : Critical.Budget.Scales c κ t) (hB : 1 ≤ B) :
    ∃ (s : Schedule c) (r : Rates s.budget),
      s.b = p.b ∧ s.β = p.β ∧ r.B = B ∧ Choice s r := by
  obtain ⟨s,hb,hβ,h⟩ := uniform p
  obtain ⟨r,he,hr⟩ := h B hB
  exact ⟨s,r,hb,hβ,he,hr⟩

theorem of_positive (hc : 0 < c) (hk : 0 < κ) (ht : 0 < t) (hB : 1 ≤ B) :
    ∃ (p : Critical.Budget.Scales c κ t) (s : Schedule c) (r : Rates s.budget),
      s.b = p.b ∧ s.β = p.β ∧ r.B = B ∧ Choice s r := by
  obtain ⟨p⟩ := Critical.Budget.choose hc hk ht
  exact ⟨p,choose p hB⟩

theorem eventually (x : Choice s r) :
    ∀ᶠ i in atTop, Real.log 10 ≤ 4*(r.t*scale i) ∧
      2*(r.t*scale i) ≤ -Real.log (s.r i) := by
  have hb := (s.positive.trans s.damping).trans s.intermediate
  have ht : 0 < r.t := by rw [x.time,Critical.Budget.tau]; positivity
  have hm : 2*r.t ≤ s.b := by
    rw [x.time,Critical.Budget.tau]
    linarith only [hb]
  filter_upwards [separated s.intermediate,
    scale_tendsto.eventually (eventually_ge_atTop (Real.log 10/(4*r.t)))] with i hi hn
  constructor
  · rw [← mul_assoc,mul_comm (4*r.t)]
    exact (div_le_iff₀ (by positivity : 0 < 4*r.t)).mp hn
  · rw [Schedule.r,Schedule.d,if_pos hi,Real.log_exp,neg_mul,neg_neg,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (scale_pos i).le

end Choice
end Critical.Readout

