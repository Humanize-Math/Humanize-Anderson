import Critical.AlarmWideDomain

/-! Only the scalar cap and the masses at the recorded points need
to be checked separately. Geometry and clock constraints at both
endpoints are consequences of the single path and the shot. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmOffSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)


structure Caps (R J A : ℝ) : Prop where
  terminal : ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      RunsIn W φ (BeforeCap (m := m) P A) (q.L+1) B (scale i.last) i
        (parameter (q.model φ (Seed.copy W 0)) i b)
        (i.y/i.length - 1) (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k → |p.c-1| < J*p.g^2/p.i.ε^2 ∧
        RunsIn W φ (BeforeCap (m := m) P A) (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)

variable {q φ W B s m u} {R J A : ℝ} {box : MassBox φ}

theorem shot_mass (history : ∀ᶠ i in Cutoff.approach u,
    Nonempty ((q.plan i).History box (Seed.copy W 0) i)) (hJ : box.M ≤ J) (R : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      |parameter (q.model φ (Seed.copy W 0)) i b - 1| < J*i.variance/i.ε^2 := by
  filter_upwards [history,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R]
    with i hi hface hc
  intro b hb
  let e := hi.some
  have hx := hc (q.plan i) e (e.ready hface).1 b hb
  rw [e.box] at hx
  let x := parameter (q.model φ (Seed.copy W 0)) i b
  change 1-box.offset i < x ∧ x < 1+box.offset i at hx
  have hs : |x-1| < box.offset i :=
    abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  exact hs.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ i.variance_pos.le) (sq_nonneg _))

theorem Caps.sampled (h : q.Caps φ W B s m u R J A)
    (hR : 0 < R) (hJ : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) β q.L B) (hp : q.SinglePath u) :
    q.Sampled φ W u s m B R (WideDomain W φ m q.L B J A) := by
  obtain ⟨T,ht⟩ := hs s
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  constructor
  · have hm := (Cutoff.variance_zero (u := u)).const_mul J
    rw [mul_zero] at hm
    have hu : 0 < 2*β/1000 := by have := s.beta; positivity
    filter_upwards [h.terminal,Seed.limit (max T D),shot_mass history hJ R,
      Seed.defect hu,terminal_corridor,
      hm.eventually (ge_mem_nhds (add_pos_of_nonneg_of_pos q.hL zero_lt_one))]
      with i hi hN hmass hx hc hL
    intro b hb hn r
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN.1
    have he := (ht _ h₁ i hN.2.1 hN.2.2.1 hN.2.2.2).1
    exact wide_terminal r he (hd _ h₂ i hN.2.1) hc hx (hmass b hb) hL hn _ (hi b hb hn r)
  · filter_upwards [h.recorded,hp.guard hR,Guard.range q u s.beta,
      Seed.record_limit (max T D)] with j hj hg hu hN
    filter_upwards [hj,hg,hu,hN] with i hi hg hu hN
    intro b hb k hk x p hv hn r
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hN k hk)
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have he := (ht _ h₁ p.i hl' hh' p.size.strength).1
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    exact wide_recorded p r he (hd _ h₂ p.i hl') h₀.1 h₀.2.1 h₀.2.2
      (hi b hb k hk hv).1 hn ((hi b hb k hk hv).2 hn r)

end Critical.Trajectory.Chart

