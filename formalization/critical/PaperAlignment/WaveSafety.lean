import PaperAlignment.WaveLocation
import PaperAlignment.SingleSampled

/-! A physical reading inside the domain selected by the actual cap.
The reference exists at I, before estimating any change of the clock. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))


open FirstContact
variable {B J A H : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)
    {rates : Contact.Rates} {tail : TailRange}

open Waves Reset Reset.Comparison Seed

structure Interior (B J A : ℝ) (k : ℕ) (p : Record.Point (scale k) q.L) where
  r : Seed.Mesh s.setup (scale k) (Seed.micro (q.L+1) B p.i)
  h : Seed.Start φ (Seed.copy W 0) s.setup (q.L+1) B (scale k) p.i
  ht : Fits s.setup (scale k) ⌊p.i.length⌋₊ m.width.B
  hp : Principal p.kinetic
  hd : d.s.β ≤ 10*s.δ
  w : SectionAt r
  hw : w.s = 2*d.s.β*scale k
  band : Half.Domain W φ m q.L B J A (Tilt.course W φ m p r h p.c)
  cube : Modes.matrixCube p.G (1/Real.sqrt (scale k))
  v : Reference (recordContact W φ m p r h ht hp hd w)
  hv : v.G = 1

theorem interior_exists (hs : q.SinglePath u)
    (ha : q.Alarms φ W u B s m)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B)
    (hd : d.s.β ≤ 10*s.δ) (hu : d.s.β ≤ 1/100000000)
    (h : ∀ U, 0 < U → q.Sampled φ W u s m B U (Half.Domain W φ m q.L B J A)) :
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ k in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) k →
        Nonempty (q.Interior φ W d s m B J A k (q.Mark (i n) (a n) k)) := by
  intro i a x hi hx
  let R := |x|+1
  have hr : 0 < R := by unfold R; positivity
  have hub : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [ht,scale_tendsto.eventually (wave_reference W φ m (L:=q.L) (B:=B) s.beta),hs.guard hr,(h R hr).recorded,q.numerical φ W u d s m hs ha hi hx hl]
    with j h₀ h₁ h₂ h₃ h₄
  filter_upwards [hi.eventually h₂,hi.eventually h₃,h₄,hub,hl.eventually (eventually_gt_atTop j)]
    with n hg he hn hb hy
  intro hgen
  let p := q.Mark (i n) (a n) j
  have hg' := (hg _ hb j le_rfl hy.le).2
  rw [matrixAt,if_pos hy] at hg'
  have hk : j ∈ Finset.Ico j (i n).last := Finset.mem_Ico.mpr ⟨le_rfl,hy⟩
  have hr' := he _ hb j hk hgen
  have hp := h₀ p
  let b := hp.layers.1
  obtain ⟨r⟩ := b.grid_exists
  have hh : Half.Domain W φ m q.L B J A (Tilt.course W φ m p r b p.c) := by
    unfold Tilt.course
    rw [p.size.length]
    exact hr' b.good.2.1.1 r
  have hpr := principal_of_valid d s p (hn hgen).1
  obtain ⟨w,hw,_⟩ := wave_face W φ hu (scale_pos j) p r b
  obtain ⟨v,hv⟩ := h₁ p r b hp.range.grid.fits hpr hd w hg'
  exact ⟨⟨r,b,hp.range.grid.fits,hpr,hd,w,hw,hh,hg',v,hv⟩⟩

end Critical.Trajectory.Chart
