import Critical.PathGuard
import Critical.PathPrefixTravel

/-! No matrix and clock assumptions on the remote part of a returning
strip are needed. The strengthened validity test does not change
the old comparison data at bounded displacements. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u β B C δ x : ℝ} {q : Chart} {s : Seed.Plan β} {m : Method s.setup}
  {i : Cutoff} {j : ℕ}


def guarded (q : Chart) : Chart :=
  {q with valid := fun i x j => q.valid i x j ∧ q.Guard i x j}

theorem Propagation.guard (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ {i : Cutoff} {x : ℝ} {q : Chart}, q.Propagation C δ i x j →
      ∀ l, j ≤ l → l ≤ i.last → q.Guard i x l := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((afford hC hδ).and (afford_matrix hC))
  filter_upwards [eventually_ge_atTop k] with j hj
  intro i x q h l hl hu
  induction hu using Nat.decreasingInduction with
  | self => exact Guard.last ..
  | of_succ n hn ih =>
    obtain ⟨ht,hm⟩ := hk n (hj.trans hl)
    exact Guard.previous hn hC ht hm (h.1 n hl hn) (h.2 n hl hn) (ih (Nat.le_succ_of_le hl))

theorem SinglePath.guard (h : q.SinglePath u) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
      ∀ l, j ≤ l → l ≤ i.last → q.Guard i ((q.plan i).base+i.width*a) l := by
  obtain ⟨C,δ,hC,hδ,hp⟩ := h.propagate hr
  filter_upwards [hp,Propagation.guard hC hδ] with j hj ht
  filter_upwards [hj] with i hi a ha
  exact ht (hi a ha)

theorem Guard.range (q : Chart) (u : ℝ) (hb : 0 < β) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ x : ℝ, ∀ l, j ≤ l → l < i.last →
      q.Guard i x l →
      let p := q.point l (q.record i x l)
      matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
        matrixCube p.G (1/Real.sqrt p.i.length) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (scale_tendsto.eventually (Seed.relative_clock (by positivity : 0 < 2*β/1000) (5+2*|u|)))
  filter_upwards [eventually_ge_atTop k,scale_tendsto.eventually
    (eventually_ge_atTop (256:ℝ))] with j hj hn
  filter_upwards [Seed.terminal_clock (u := u)] with i hi x l hl hk' hg
  have hN := hn.trans (scale_mono hl)
  let p := q.point l (q.record i x l)
  have he : p.i.length = scale l := (q.record i x l).length l
  have hv := hg.2
  rw [matrixAt,if_pos hk'] at hv
  change matrixCube p.G (1/16) ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
    matrixCube p.G (1/Real.sqrt p.i.length)
  rw [he]
  refine ⟨fun a b => (hv a b).trans ?_,?_,hv⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN]))
  let Y := Record.Box.clock l (q.record i x l)
  have hy : 2 ≤ Y := (q.record i x l).clock_lower l (by linarith only [hN])
  refine hk l (hj.trans hl) Y hy ?_
  have h₀ : allowance l ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have h₁ := hg.1.trans h₀
  simp only [adjusted,clockAt,lengthAt,if_pos hk'] at h₁
  have h₂ := abs_sub_le (couplingClock Y-scale l) (couplingClock i.y-i.length) 0
  simp only [sub_zero] at h₂
  unfold Y at *
  linarith only [h₁,h₂,hi.2]

end Critical.Trajectory.Chart
