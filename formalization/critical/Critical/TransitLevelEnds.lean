import Critical.TransitLevelBoth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelEndsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


variable {p f A z} {C : ℝ}

theorem Travelled.ends (h : p.Travelled f A z J C u) (hC : 0 < C) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x l, j ≤ l → l < i.last →
      v.valid i x (l+1) → p.Present f A i x l →
      let w := v.record i (v.plan i).base (l+1)
      let y := v.record i x (l+1)
      v.ShortClock (v.point (l+1) w) → v.ShortClock (v.point (l+1) y) →
        Ends (d.s.β/2) (max C z.D) (l+1) w y := by
  intro v
  have he : Tendsto (fun j => 1/Real.sqrt (scale j)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,Function.comp_def] using
      scale_tendsto.inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    (he.eventually (ge_mem_nhds (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)))
  filter_upwards [h,eventually_ge_atTop j₀] with j hj hj₀
  filter_upwards [hj] with i hi
  intro x l hl hl' hv hx w y hw hy
  have hm (a : ℝ) (ha : a = (v.plan i).base ∨ a = x) :
      matrixCube (v.record i a (l+1)).matrix (max C z.D/scale (l+1)) := by
    have hn := scale_pos (l+1)
    rcases Nat.eq_or_lt_of_le hl' with ht|ht
    · have hlast : matrixCube (v.record i a (l+1)).matrix (z.D/scale (l+1)) := by
        rw [show l+1=i.last from ht]
        exact (p.installed_top f A z J i a).1
      exact fun m n => (hlast m n).trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)
    have hprop := (hi x l hl hl' hv hx a ha).2
    have hf := hprop.matrix_bound hC le_rfl ht
    exact fun m n => (hf m n).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  have hc := h₀ (l+1) (Nat.le_succ_of_le (hj₀.trans hl))
  exact Link.ends (hC.le.trans (le_max_left _ _)) (hm _ (.inl rfl)) (hm _ (.inr rfl))
    (hw.2.trans hc) (hy.2.trans hc)

end Batch
end Critical.Shield.Method.Vary
