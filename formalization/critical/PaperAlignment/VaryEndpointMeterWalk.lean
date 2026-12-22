import PaperAlignment.VaryEndpointMeterDoor

/-! A record after a strip is tested only once its law has been reached.
Control of the real-law reset up to that vertex needs no lower mark. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyMeterWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


namespace Walk
variable {w : PAM4D.Grid 4 → ℂ} {ε α : ℝ}

theorem meter_propagates
    (hw : FourierForm.Bounded w) (hε : 0 < ε)
    (hb : 0 < α) (ha : 20*α ≤ 1) (hl : LensWindow W φ m B J b.B α r)
    (hr : ∀ᶠ N in atTop, ReadOn W φ m B J b.B A H N r w (ε/2)) :
    ∀ᶠ k in atTop, ∀ {f : VaryEndpoint.Frame} (p : Walk W m B f b k),
      p.Control J A H r → ∀ z ∈ Shooting.points (b.ends f.i),
      Trajectory.Body.Safe β J f.i.length (f.body z) →
      ε ≤ probeTest (f.law φ W z) MatrixProbe.diag w → (p.plan A).Safe z := by
  obtain ⟨C,hC,hL⟩ := hl
  let D := C + 33*r.K
  have hd : 0 < D := by unfold D; linarith only [hC,r.size]
  have hD : C ≤ D := by unfold D; linarith only [r.size]
  have hD' : r.K ≤ D := by unfold D; linarith only [hC,r.size]
  obtain ⟨g,hg⟩ := MatrixProbe.diag_linear hw
  have hg' : 0 ≤ Trajectory.probeScale g := zero_le_one.trans (le_max_left _ _)
  have he (d : ℝ) (hd : 0 < d) :
      Tendsto (fun n : ℝ => Real.exp (-d*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id : Tendsto (fun n : ℝ => n) atTop atTop).const_mul_atTop hd)
  have hp := ((he α hb).const_mul (2*D)).const_mul (Trajectory.probeScale g)
  rw [mul_zero,mul_zero] at hp
  have hm := RealAxis.eventual_resets (φ := φ) (W := Seed.copy W 0) hb ha hd
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hr.and (hL.and (hm.and
    ((eventually_ge_atTop (1:ℝ)).and ((hp.eventually (ge_mem_nhds (half_pos hε))).and
      ((he (α/3) (by positivity)).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))))))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with k hk
  intro f p h z hz hs htest
  let μ (l : ℕ) := stateLaw W φ (f.i.stopLength l) (p.state l z)
  have h₀ : μ 0 = f.law φ W z := by
    change stateLaw W φ f.i.length (f.body z) = _
    rw [stateLaw,dif_pos f.i.length_pos,f.record_law _ _ hs.toInside,
      VaryEndpoint.Frame.law,copied_law]
    rfl
  have hbase := (scale_mono h.last.le).trans (f.i.dyadic h.length).1
  have hh (n : ℕ) (hn : n ≤ f.i.last+1-k) :
      (∀ l ≤ n, |(p.plan A).F l z| ≤ b.B) ∧
        dist (lawHomeo.symm (μ n)) (lawHomeo.symm (μ 0)) ≤
          2*D*Real.exp (-α*f.i.stopLength n) := by
    induction n with
    | zero =>
      refine ⟨?_,by rw [dist_self]; positivity⟩
      intro l hzero
      rw [Nat.eq_zero_of_le_zero hzero]
      exact h.meter_start hz hs (hT _ (hk.trans hbase)).1 ((half_le_self hε.le).trans htest)
    | succ n ih =>
      have hn' : n < f.i.last+1-k := hn
      obtain ⟨hmarks,hprev⟩ := ih (Nat.le_of_lt hn')
      have hstem := h.stem (Nat.le_of_lt hn') hz hmarks
      let L := f.i.stopLength n
      let N := f.i.stopLength (n+1)
      have hsep : (4/3)*N ≤ L := (f.i.stop_separation h.length (show n ≤ f.i.last by omega)).1
      have hscale := f.i.stop_lower h.length h.last hn'
      obtain ⟨hread,hR,hreset,hN,hsmall,hhalf⟩ := hT N (hk.trans hscale)
      obtain ⟨c,hc,hsteps⟩ := h.law_step hn' hstem (hR N ⟨le_rfl,by linarith only [hN]⟩) hN hC
      have hdist : dist (lawHomeo.symm (μ (n+1))) (lawHomeo.symm (μ n)) ≤
          D*Real.exp (-α*N) :=
        (hreset ((hsteps.charge hD).close (hc.trans
          (mul_le_mul_of_nonneg_right hD' (pow_nonneg (zero_le_one.trans hN) 5))))).mesh.bound
      have hex : Real.exp (-α*L) ≤ 1/2*Real.exp (-α*N) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hsep hb.le])
      have hdist' : dist (lawHomeo.symm (μ (n+1))) (lawHomeo.symm (μ 0)) ≤
          2*D*Real.exp (-α*N) := by
        refine (dist_triangle _ (lawHomeo.symm (μ n)) _).trans ((add_le_add hdist hprev).trans ?_)
        change D*Real.exp (-α*N)+2*D*Real.exp (-α*L) ≤ _
        refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 2*D))).trans_eq ?_
        ring
      have hdiag := (Trajectory.detector_law (q:=MatrixProbe.diag) (w:=w) g hg
        (lawHomeo.symm (μ (n+1))) (lawHomeo.symm (μ 0))).trans
        ((mul_le_mul_of_nonneg_left hdist' hg').trans hsmall)
      rw [lawHomeo.apply_symm_apply,lawHomeo.apply_symm_apply,h₀] at hdiag
      refine ⟨?_,hdist'⟩
      intro l hle
      rcases Nat.eq_or_lt_of_le hle with heq|hlt
      · subst l
        exact h.meter_next hn' hstem hread (show ε/2 ≤ probeTest (μ (n+1)) MatrixProbe.diag w
          from by linarith only [htest,(abs_le.mp hdiag).1])
      exact hmarks l (Nat.le_of_lt_succ hlt)
  exact ⟨hz,(hh _ le_rfl).1⟩

end Walk
end Critical.Shield.Method.Vary.MatrixStart
