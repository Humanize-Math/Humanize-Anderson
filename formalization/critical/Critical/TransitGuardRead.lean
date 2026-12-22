import Critical.TransitMark

/-! The meaning of the recorded mean and clock can be recovered
locally from a guard. A proof of control further down the path is
not needed to compare the current observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGuardReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath


theorem exact_of_guard {u : ℝ} (hb : 0 < B) (hm : ∀ v, p.Mounted v u J A f) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ l, j ≤ l → l ≤ i.last →
      v.Guard i x l → v.ExactAt φ W d B s m l (v.record i x l) := by
  intro v
  filter_upwards [p.installed_uniform f A z hb hm] with j hj
  filter_upwards [hj] with i hi x l hl hk hg
  exact v.exact_at φ W d B s m i x l (hi x l hl hk hg)

theorem clock_of_guard (u : ℝ) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ x : ℝ, ∀ l, j ≤ l → l ≤ i.last → v.Guard i x l →
      (l = i.last → p.TopClock f A z J i x) →
        v.ShortClock (v.point l (v.record i x l)) := by
  intro v
  filter_upwards [Chart.Guard.sqrt_range v u,
    scale_tendsto.eventually (eventually_ge_atTop (z.D^2))] with j hj hh
  filter_upwards [hj] with i hi
  intro x l hl hk hg ht
  rcases hk.eq_or_lt with he|he
  · subst l
    refine ⟨?_,ht rfl⟩
    have hu := (p.installed_top f A z J i x).1
    have hn := scale_pos i.last
    have hb : z.D/scale i.last ≤ 1/Real.sqrt (scale i.last) := by
      rw [div_le_div_iff₀ hn (Real.sqrt_pos.mpr hn),one_mul]
      exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hh.trans (scale_mono hl)))
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn.le)
    exact fun r t => (hu r t).trans hb
  obtain ⟨_,h₁,h₂⟩ := hi x l hl he hg
  rw [(v.point l (v.record i x l)).size.length] at h₁ h₂
  exact ⟨h₂,h₁⟩


variable {u U : ℝ}

theorem mark_of_guard (hstd : p.Standard) (hb : 0 < B) (hU : 0 < U)
    (hm : ∀ v, p.Mounted v u J A f) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ hi : 1 ≤ i.length, ∀ l, j ≤ l → ∀ hk : k ≤ l, ∀ hl : l < i.last,
      let w := p.centerGauge i hi (hk.trans_lt hl) l hk hl
      let c := (p.plan f A i).base
      (∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe d.s.β J (scale l)
        (p.vertexState i (c+i.width*a) l)) →
      (∀ a : ℝ, |a| ≤ U → v.Guard i (c+i.width*a) l) →
      (∀ a : ℝ, |a| ≤ U → |v.measuredShift i a l| ≤ 2*U+1) →
      ∀ a : ℝ, |a| ≤ U →
        |w.mark (p.vertexState i (c+i.width*a) l)-w.mark (p.vertexState i c l)| ≤ 1 := by
  intro v
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp ((v.stored_gap φ W d B s m U).and
    ((ht.comp scale_tendsto).eventually (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ) < 256)))))
  filter_upwards [p.exact_of_guard f A z hb hm,eventually_ge_atTop j₀] with j hj hj'
  filter_upwards [hj] with i he
  intro hi l hj hk hl w c hs hg hshift a ha
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have hbase := hs 0 hz
  have hbase' := he _ l hj hl.le (hg 0 hz)
  rw [mul_zero,add_zero] at hbase hbase'
  obtain ⟨hgap,hn⟩ := h₀ l (hj'.trans hj)
  rw [p.vertex_mark f A z hstd hi hk hl (hs a ha) hn,p.vertex_mark f A z hstd hi hk hl hbase hn]
  exact (hgap hl hbase' (he _ l hj hl.le (hg a ha)) (hshift a ha)).trans
    (by linarith only [Real.sqrt_le_one.mpr (by linarith only [s.short] : d.s.β/2 ≤ 1)])


end Batch
end Critical.Shield.Method.Vary
