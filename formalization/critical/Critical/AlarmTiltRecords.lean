import Critical.AlarmTiltMove
import Critical.AlarmTiltScope

/-! Only the complete dyadic records now require a stopped reading.
All original endpoints, including zero displacement, follow from
the open comparison segment at unit displacement. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltRecordsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)



structure OneRecords (R A : ℝ) : Prop where
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k →
        Method.Half.One W φ m A (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)


variable {q φ W B s m u} {R J A T : ℝ}
    {d : LocalPlan (q.rate/2)} {s' : Seed.Plan d.s.β} {m' : Method s'.setup}
    {mesh : q.RadialChoice d B s'} {align : ℕ → Record.Box → Record.Box → ℝ}
    {box : MassBox φ} {rates : FirstContact.Contact.Rates} {e : TailRange} {H : ℝ}

theorem OneRecords.caps (h : q.OneRecords φ W B s' m' u R A)
    [StandardBorelSpace Ω] [Nonempty Ω]
    (x : q.OffSteps φ W d B s' m' mesh align u (Method.Half.Domain W φ m' q.L B J (4*A)) 1)
    (y : Tilt.Data W φ m' q.L B J T rates e H)
    (hL : 0 < q.L) (hR : 0 < R) (ha : 0 < A) (htop : 4*A < T)
    (hJ : Method.Half.threshold φ q.L B A < J) (hj : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) (hp : q.SinglePath u) :
    q.Caps φ W B s' m' u R J T := by
  obtain ⟨U,ht⟩ := y.seeds s'.half
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s'.half.setup m'.half.width.B)
  obtain ⟨V,hu'⟩ := eventually_atTop.mp
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3))))
  let T₀ := max (max U D) V
  constructor
  · filter_upwards [x.terminal y (by linarith only [ha,htop]) htop hL hj history hs R] with i hi
    exact fun b hb hn r => (hi b hb hn r).1
  · filter_upwards [h.recorded,hp.guard hR,Guard.range q u s'.beta,
      Seed.record_limit T₀] with j hj hg hu hN
    filter_upwards [hj,hg,hu,hN] with i hi hg hu hN
    intro b hb k hk x p hv
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hN k hk)
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have he := (ht _ (max_le_iff.mp h₁).1 p.i hl' hh' p.size.strength).1
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    have hb' := Method.Half.one_check m' W φ ha hJ y.close p (p.i.y*Real.sqrt p.G.det/scale k-1)
      (hl'.trans hh') (Seed.recorded_principal p h₀.1) he (hd _ (max_le_iff.mp h₁).2 p.i hl')
      (hu' _ (h₂.trans hl')) (hi b hb k hk hv)


    refine ⟨hb'.1,?_⟩
    intro hn r l hl hs t ht
    exact (hb'.2 hn r l hl hs t ht).trans_le (mul_le_mul_of_nonneg_right htop.le p.i.variance_pos.le)

end Critical.Trajectory.Chart
