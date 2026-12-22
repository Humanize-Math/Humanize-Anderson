import Critical.TransitGateChosen
import Critical.TransitEndChord

/-! A one-sided alignment between two recorded trajectories. The
displaced trajectory keeps its own physical mass on both meshes. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitOneChordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}



def ShiftedMass (J A : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let k := j+1
  let y := q.point k (z k)
  let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l y.i y.G
  ∃ a : ℝ, |a| ≤ q.L*Real.exp (2*scale k) ∧
    (q.Same k (p k) (z k) → a = (q.point k (p k)).c) ∧
    F k a = q.localMean φ W d B s m k (p k) ∧
    q.SafeMasses φ W d B s m J A y k (uIoo a y.c) ∧
    q.SafeMasses φ W d B s m J A y j (uIoo a y.c) ∧
    |q.localMean φ W d B s m j (p j) - F j a| ≤ Real.exp (-(8*(2*q.massRate))*scale j)

variable {q φ W d B s m} {k j : ℕ}

theorem EndSegments.shifted {i : Cutoff} {x : ℝ} (h : q.EndSegments φ W d B s m J A j)
    (hj : 1 ≤ scale j) (hη : 0 < q.η) (hv : j < i.last)
    (hi : Record.Corridor i.length i) (hs : |i.y/i.length-1| ≤ 1/Real.sqrt i.length)
    (hb : |(q.plan i).base| ≤ q.L*Real.exp (2*i.length))
    (hc : q.ShortClock (q.point (j+1) (q.record i x (j+1))))
    (he : j+1 = i.last → |x| ≤ q.L*Real.exp (2*i.length) ∧
      q.LastSegment φ W d B s m J A i x)
    (ch : q.ShiftedMass φ W d B s m J A i x j)
    (hz : let y := q.point (j+1) (q.record i x (j+1))
      |q.localMean φ W d B s m j (q.record i x j) -
        q.physicalMean φ W d B s m (q.radialChoice d B s) j y.i y.G y.c| ≤
          Real.exp (-(8*(2*q.massRate))*scale j))
    (ht : j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
      q.HeldMeans φ W d B s m (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
        (q.record i (q.plan i).base (j+1)) (q.record i x (j+1)) (scale j)) :
    q.ReturnLines φ W d B s m i x j 7 := by
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let y := q.point (j+1) (z (j+1))
  let F (l : ℕ) := q.physicalMean φ W d B s m (q.radialChoice d B s) l y.i y.G
  obtain ⟨a,ha,hsame,heq,hup,hlo,hbase⟩ := ch
  have hn := scale_pos (j+1)
  have hl := h j le_rfl y (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) a ha hc hlo
  have hk := h (j+1) (Nat.le_succ j) y le_rfl (by linarith only [hn]) a ha hc hup
  have hα : 1/4*scale j^(-q.η) ≤ 1/2 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hη.le)]
  have he' := q.align_segment φ W d B s m hsame ha heq hk hα
  unfold ReturnLines
  dsimp only
  rw [he']
  refine ⟨⟨broaden hl (mul_pos s.beta (scale_pos j)) hn (scale_pos j),hbase,hz⟩,
    ⟨broaden hk (mul_pos s.beta hn) hn (scale_pos j),?_,?_⟩,?_⟩
  · dsimp only at heq
    rw [heq,sub_self,abs_zero]
    exact (Real.exp_pos _).le
  · change |F (j+1) y.c - F (j+1) y.c| ≤ _
    rw [sub_self,abs_zero]
    exact (Real.exp_pos _).le
  intro hl
  obtain ⟨hx,hlast⟩ := he hl
  have hd := dyadic_of_lt hv
  rw [← hl] at hd
  have hh' := hlast hi hx
  rw [← hl] at hh'
  have hu := h (j+1) (Nat.le_succ j) _ hd.1 hd.2.le _ hb (q.short_terminal hi hx hs) hh'
  exact ⟨broaden hu (mul_pos s.beta (scale_pos _)) i.length_pos (scale_pos j),ht hl hi hx⟩

end Critical.Trajectory.Chart
