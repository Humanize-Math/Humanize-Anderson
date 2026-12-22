import Critical.MeterTrack
import Critical.RollingTest

/-! Continuity of the actual stage potential on countable paths, with
no simultaneous choice of a version over all mollification scales. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

private theorem change_bound (s : Gauge W φ m B A) (hj : j ≤ s.grid.k) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ {w u : Input} (h : s.Room w) (g : s.Room u) (z : ℕ → Ω),
      ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ C*(K*dist w u +
      8*‖φ.sample (Seed.copy W 0) h.data.i.ε z - φ.sample (Seed.copy W 0) g.data.i.ε z‖) := by
  let a := Real.pi / Real.sqrt (A+2)
  let T := B*Real.exp (2*(A+2))
  have hb := (s.start 0).hb
  have hn := s.pos
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  let L := T/a+2*T+1
  have hl : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let M := q.setup.potential/s.startTime
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  obtain ⟨C,hC,hc⟩ := m.phase_change W s.grid s.rolling_good.2.1.1 j hm
  refine ⟨C,L,zero_le_one.trans hC,?_⟩
  intro w u h g z
  let X := ‖φ.sample (Seed.copy W 0) h.data.i.ε z - φ.sample (Seed.copy W 0) g.data.i.ε z‖
  have hp : 0 ≤ X := norm_nonneg _
  have hx : dist w u ≤ L*dist w u + 8*X :=
    (le_mul_of_one_le_left dist_nonneg hl).trans (le_add_of_nonneg_right (by positivity))
  rw [h.potential,g.potential]
  refine hc (restore W z) h.cube g.cube h.source g.source rfl rfl
    (h.stages hj _) (g.stages hj _) (dist_nonneg.trans hx)
    (fun i k => (h.matrix_dist g i k).trans hx) ?_
  have hm := VaryMatrix.initial_motion W φ h.data.kinetic g.data.kinetic h.data.c g.data.c
    hb.le ha (i := h.data.i) (j := g.data.i) h.coupling_min g.coupling_min z hp
    (fun x => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans
        ((φ.sample (Seed.copy W 0) h.data.i.ε z -
          φ.sample (Seed.copy W 0) g.data.i.ε z).norm_coe_le_norm x))
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right h.maximum ha.le)
    (h.coupling_dist g) (abs_nonneg _) (div_nonneg ht ha.le)
  have h₂ := add_le_add (h.threshold_dist g) (mul_le_mul_of_nonneg_right g.coupling_max hp)
  exact (hm.trans (add_le_add (add_le_add h₁ h₂) (h.mass_dist g))).trans_eq
    (by unfold L T X; rw [add_mul,add_mul,one_mul]; abel)

theorem continuous_seq (hj : j ≤ s.grid.k) {a : ℕ → Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (ht : Tendsto a atTop (𝓝 w)) :
    ∀ᵐ z ∂ν₀, Tendsto (fun n => s.potentialAt j (a n) z) atTop (𝓝 (s.potentialAt j w z)) := by
  classical
  let h := hw.self_of_nhds
  let e (n : ℕ) := if g : s.Room (a n) then g.data.i.ε else h.data.i.ε
  let D : Set ℝ := Insert.insert h.data.i.ε (Set.range e)
  have he : Tendsto e atTop (𝓝 h.data.i.ε) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ?_ (tendsto_iff_dist_tendsto_zero.mp ht))
    filter_upwards [ht.eventually hw] with n hn
    rw [show e n = hn.data.i.ε by unfold e; rw [dif_pos hn]]
    exact hn.scale_dist h
  have hD (x : ℝ) (hx : x ∈ D) : id x ∈ RollingNoise.Range (Real.exp (-(A+2))) := by
    rcases hx with rfl|⟨n,rfl⟩
    · exact h.indexScale.property
    by_cases hn : s.Room (a n)
    · rw [show e n = hn.data.i.ε by unfold e; rw [dif_pos hn]]
      exact hn.indexScale.property
    · rw [show e n = h.data.i.ε by unfold e; rw [dif_neg hn]]
      exact h.indexScale.property
  have hu : Real.exp (-(A+2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [s.pos])
  have hs := RollingNoise.sample_cont φ (Real.exp_pos _) (Seed.copy W 0) hu
    ((Set.countable_range e).insert h.data.i.ε) continuousOn_id hD
  obtain ⟨C,K,_,hc⟩ := change_bound s hj
  filter_upwards [hs] with z hz
  have hh : Tendsto (fun n => φ.sample (Seed.copy W 0) (e n) z) atTop
      (𝓝 (φ.sample (Seed.copy W 0) h.data.i.ε z)) :=
    (hz h.data.i.ε (Set.mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall fun n => Or.inr ⟨n,rfl⟩⟩)
  have hl := (((tendsto_iff_dist_tendsto_zero.mp ht).const_mul K).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp hh).const_mul (8:ℝ))).const_mul C
  rw [mul_zero,mul_zero,add_zero,mul_zero] at hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [ht.eventually hw] with n hn
  rw [show e n = hn.data.i.ε by unfold e; rw [dif_pos hn]]
  exact hc hn h z

end Gauge
end Critical.Shield.Method.Vary
