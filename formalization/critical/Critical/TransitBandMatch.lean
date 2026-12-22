import Critical.TransitBandSame

/-! The two stopped readings are enough even if the displaced
and central records agree in their cutoff and their matrix. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBandMatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}


open Vary MeanPath Body
variable {q φ W d B s m} {k j : ℕ} {a b T : ℝ}


variable (q φ W d B s m) [StandardBorelSpace Ω] [Nonempty Ω]

def Closeness (R : ℝ) (j : ℕ) : Prop :=
  ∀ p z : Record.Box,
    q.ShortClock (q.point (j+1) z) →
    q.Started φ W d B s m ((3/2)*R) (q.point (j+1) p) j →
    q.Started φ W d B s m ((3/2)*R) (q.point (j+1) z) j →
    |q.localMean φ W d B s m (j+1) z-q.localMean φ W d B s m (j+1) p| ≤
      Real.sqrt (d.s.β/2)/2 →
    q.OneStart φ W d B s m ((3/2)*R) j p z

theorem close_on_band
    (data : Tilt.Data W φ m q.L B J A rates e (|m.badRate|+12))
    (hL : q.L = 2) (hj : 1 ≤ J) (hR : 1 ≤ R) (hJ : Half.threshold φ q.L B ((3/2)*R) < J-1)
    (hr : 5*(8*R) ≤ A)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (hB : 0 < B) (norms : Collar.normalized m) (hη : 0 < q.η) (hη' : q.η < 1/512)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hw : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J (8*R))
    (hri : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*R) T) :
    ∀ᶠ j in atTop, q.Closeness φ W d B s m R j := by
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (nhds 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  have he := q.started_room φ W d B s m data hL.ge hj (by linarith only [hR]) hJ
  have hn := ht.eventually (ge_mem_nhds (show 0 < 2*d.s.β/1000 by have := s.beta; positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (hn.and (hg.and (hw.and hri))))
  filter_upwards [q.end_segments φ W d B s m hB norms hs data hη hη',
    scale_tendsto.eventually (eventually_ge_atTop N),
    scale_tendsto.eventually (eventually_ge_atTop 1)] with j hseg h₀ h₁
  intro p z hc ha hb hgap
  refine ⟨hb,fun hsame => ?_⟩
  have hd : q.ShortClock (q.point (j+1) p) := by
    unfold ShortClock
    rw [hsame.1,hsame.2]
    exact hc
  obtain ⟨hstart,hn,⟨w⟩,hww,hrr⟩ := hN _ (h₀.trans (scale_mono (Nat.le_succ j)))
  have hf (x : Record.Box) (hx : q.ShortClock (q.point (j+1) x))
      (hs' : q.Started φ W d B s m ((3/2)*R) (q.point (j+1) x) j) :
      q.FibreEnd φ W d B s m J R (j+1) x (q.point (j+1) x).c := by
    obtain ⟨_,hh,hv⟩ := hstart _ j (by rw [scale_succ,mul_comm]) hx hs'
    exact ⟨(q.point (j+1) x).mass,hh _ (by rw [sub_self,abs_zero];exact zero_le_one),
      hv _ (Nat.le_succ j)⟩
  have hu : 1/4*scale j^(-q.η) ≤ 1/2 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hη.le)]
  exact hseg.same (Nat.le_succ j) hL hu w.canonical (w.standard_canonical.agrees hL)
    (hww _) (hrr _) hn hR hr hc (hf p hd ha) (hf z hc hb) hgap hsame

end Critical.Trajectory.Chart
