import Critical.AlarmOneInput

/-! Use exactly the same stopped reading at the true cutoff and every recorded endpoint. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmOneSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)


structure OneReadings (R A : ℝ) : Prop where
  terminal : ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Method.Half.One W φ m A (q.L+1) B (scale i.last) i
        (parameter (q.model φ (Seed.copy W 0)) i b)
        (i.y/i.length - 1) (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k →
        Method.Half.One W φ m A (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)

variable {q φ W B s m u} {R J A : ℝ} {box : MassBox φ}

theorem OneReadings.caps (h : q.OneReadings φ W B s m u R A)
    (hL : 0 < q.L) (hR : 0 < R) (ha : 0 < A)
    (hJ : Method.Half.threshold φ q.L B A < J) (hδ : β ≤ 10*s.δ)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) (β/2) q.L B) (hp : q.SinglePath u) :
    q.Caps φ W B s m u R J (4*A) := by
  obtain ⟨T,ht⟩ := hs s.half
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s.half.setup m.half.width.B)
  obtain ⟨U,hu'⟩ := eventually_atTop.mp
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3))))
  let T₀ := max (max T D) U
  constructor
  · filter_upwards [h.terminal,Seed.limit T₀,terminal_corridor,
      history,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R,q.terminal_interval φ box hL]
      with i hi hN hc hist face corr inter
    intro b hb
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hN.1.trans hN.2.1)
    have he := (ht _ (max_le_iff.mp h₁).1 i le_rfl (by linarith only [i.length_pos])
      hN.2.2.2).1
    let e := hist.some
    have hy := corr (q.plan i) e (e.ready face).1 b hb
    rw [e.box] at hy
    let x := parameter (q.model φ (Seed.copy W 0)) i b
    have hxy : |x| ≤ q.L*Real.exp (2*i.length) := inter x ⟨hy.1.le,hy.2.le⟩
    let p := q.terminalPoint i x hc hxy
    exact (Method.Half.one_check m W φ ha hJ hδ p (i.y/i.length - 1) hN.2.2.1
      Seed.free_principal he (hd _ (max_le_iff.mp h₁).2 i le_rfl) (hu' _ h₂) (hi b hb)).2
  · filter_upwards [h.recorded,hp.guard hR,Guard.range q u s.beta,
      Seed.record_limit T₀] with j hj hg hu hN
    filter_upwards [hj,hg,hu,hN] with i hi hg hu hN
    intro b hb k hk x p hv
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hN k hk)
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have he := (ht _ (max_le_iff.mp h₁).1 p.i hl' hh' p.size.strength).1
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    exact Method.Half.one_check m W φ ha hJ hδ p (p.i.y*Real.sqrt p.G.det/scale k-1)
      (hl'.trans hh') (Seed.recorded_principal p h₀.1) he (hd _ (max_le_iff.mp h₁).2 p.i hl')
      (hu' _ (h₂.trans hl')) (hi b hb k hk hv)

end Critical.Trajectory.Chart

