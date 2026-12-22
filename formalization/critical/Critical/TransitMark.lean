import Critical.TransitSustain
import Critical.AlarmAlignChart

/-! At an interior dyadic node, a bounded difference of stored
readings gives the required continuity estimate on the actual gauge.
This uses the canonical choice of the descent meshes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem vertex_record (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hs : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j)) :
    let v := p.installed f A z J
    v.point j (v.record i x j) = Trajectory.Body.record (scale_pos j) (p.vertexState i x j) := by
  intro v
  have he := p.installed_agree f A z (J:=J) (x:=x) hi hj hl.le (fun _ _ => hs.toInside)
  rw [p.snapshot_eq hs (fun h => (hl.ne h).elim)] at he
  exact (state_record _ _).symm.trans (congrArg (Trajectory.Body.record (scale_pos j)) he)

theorem vertex_mark (hstd : p.Standard) (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hs : Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j))
    (hn : 1/Real.sqrt (scale j) ≤ d.s.β/256) :
    let v := p.installed f A z J
    let w := p.centerGauge i hi (hj.trans_lt hl) j hj hl
    w.mark (p.vertexState i x j) = v.localMean φ W d B s m j (v.record i x j) := by
  intro v w
  have he : w.Agrees (v.radialChoice d B s) := (hstd i hi _ j hj hl).agrees rfl
  unfold Chart.localMean
  rw [p.vertex_record f A z hi hj hl hs]
  exact Gauge.mark_physical v d (v.radialChoice d B s) w rfl hn hs (he _)

variable {u U : ℝ}

theorem center_mark (hstd : p.Standard) (hb : 0 < B) (hU : 0 < U)
    (hm : ∀ v, p.Mounted v u J A f) (hp : (p.installed f A z J).SinglePath u) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ hi : 1 ≤ i.length, ∀ l, j ≤ l → ∀ hk : k ≤ l, ∀ hl : l < i.last,
      let w := p.centerGauge i hi (hk.trans_lt hl) l hk hl
      let c := (p.plan f A i).base
      (∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe d.s.β J (scale l)
        (p.vertexState i (c+i.width*a) l)) →
      (∀ a : ℝ, |a| ≤ U → |v.measuredShift i a l| ≤ 2*U+1) →
      ∀ a : ℝ, |a| ≤ U →
        |w.mark (p.vertexState i (c+i.width*a) l)-w.mark (p.vertexState i c l)| ≤ 1 := by
  intro v
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp ((v.stored_gap φ W d B s m U).and
    ((ht.comp scale_tendsto).eventually (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ) < 256)))))
  filter_upwards [p.installed_exact f A z hb hU hm hp,eventually_ge_atTop j₀] with j hj hj'
  filter_upwards [hj] with i he
  intro hi l hj hk hl w c hs hshift a ha
  have hz : |(0:ℝ)| ≤ U := by rw [abs_zero]; exact hU.le
  have hbase := hs 0 hz
  have hbase' := he 0 hz l hj hl.le
  rw [mul_zero,add_zero] at hbase hbase'
  obtain ⟨hgap,hn⟩ := h₀ l (hj'.trans hj)
  rw [p.vertex_mark f A z hstd hi hk hl (hs a ha) hn,p.vertex_mark f A z hstd hi hk hl hbase hn]
  exact (hgap hl hbase' (he a ha l hj hl.le) (hshift a ha)).trans
    (by linarith only [Real.sqrt_le_one.mpr (by linarith only [s.short] : d.s.β/2 ≤ 1)])


end Batch
end Critical.Shield.Method.Vary
