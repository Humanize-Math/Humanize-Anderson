import Critical.AlarmHalfDomain

/-! The two physical endpoints now share the same full-length family of estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmHalfSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)


variable {q φ W B s m u} {R J A : ℝ} {box : MassBox φ}

theorem Caps.half (h : q.Caps φ W B s m u R J A)
    (hL : 0 < q.L) (hR : 0 < R) (hJ : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) β q.L B) (hp : q.SinglePath u) :
    q.Sampled φ W u s m B R (Method.Half.Domain W φ m q.L B J A) := by
  obtain ⟨T,ht⟩ := hs s
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  constructor
  · have hu : 0 < 2*(β/2)/1000 := by have := s.beta; positivity
    filter_upwards [h.terminal,Seed.limit (max T D),shot_mass history hJ R,
      Seed.defect hu,terminal_corridor,
      history,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R,q.terminal_interval φ box hL]
      with i hi hN hmass hx hc hist face corr inter
    intro b hb hn r
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN.1
    have he := (ht _ h₁ i hN.2.1 hN.2.2.1 hN.2.2.2).1
    let e := hist.some
    have hy := corr (q.plan i) e (e.ready face).1 b hb
    rw [e.box] at hy
    let x := parameter (q.model φ (Seed.copy W 0)) i b
    have hxy : |x| ≤ q.L*Real.exp (2*i.length) := inter x ⟨hy.1.le,hy.2.le⟩
    let p := q.terminalPoint i x hc hxy
    refine ⟨hi b hb hn r,i.length,scale i.last,p,r,he,hd _ h₂ i hN.2.1,Seed.free_principal,
      hmass b hb,?_,?_,?_⟩
    · simpa only [p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hx
    · intro l k
      change |(1 : KineticMatrix) l k - (1 : KineticMatrix) l k| ≤ 1/Real.sqrt i.length
      rw [sub_self,abs_zero]
      positivity
    · have h₀ : p.i.y*Real.sqrt p.G.det/p.i.length - 1 = i.y/i.length - 1 := by
        simp only [p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
      rw [h₀]; rfl
  · filter_upwards [h.recorded,hp.guard hR,Guard.range q u s.half.beta,
      Seed.record_limit (max T D)] with j hj hg hu hN
    filter_upwards [hj,hg,hu,hN] with i hi hg hu hN
    intro b hb k hk x p hv hn r
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hN k hk)
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have he := (ht _ h₁ p.i hl' hh' p.size.strength).1
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    refine ⟨(hi b hb k hk hv).2 hn r,scale k,scale k,p,r,he,hd _ h₂ p.i hl',
      Seed.recorded_principal p h₀.1,(hi b hb k hk hv).1,h₀.2.1,h₀.2.2,?_⟩
    have he' : p.i.y*Real.sqrt p.G.det/p.i.length - 1 = p.i.y*Real.sqrt p.G.det/scale k - 1 := by
      rw [p.size.length]
    rw [he']

end Critical.Trajectory.Chart

