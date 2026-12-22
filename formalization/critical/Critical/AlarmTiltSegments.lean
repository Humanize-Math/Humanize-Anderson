import Critical.AlarmTiltPins
import Critical.AlarmTiltRecover

/-! A stopped reading is needed only for a collapsed comparison
segment. Otherwise an interior point of the same segment suffices. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltSegmentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)



variable {q φ W B s m u} {R J A T : ℝ}
    {d : LocalPlan (q.rate/2)} {s' : Seed.Plan d.s.β} {m' : Method s'.setup}
    {mesh : q.RadialChoice d B s'} {align : ℕ → Record.Box → Record.Box → ℝ}
    {box : MassBox φ} {rates : FirstContact.Contact.Rates} {e : TailRange} {H : ℝ}
    [StandardBorelSpace Ω] [Nonempty Ω]

theorem PinRecords.caps (h : q.PinRecords φ W B s' m' align u R A)
    (x : ∀ U : ℝ, 0 < U →
      q.OffSteps φ W d B s' m' mesh align u (Method.Half.Domain W φ m' q.L B J T) U)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (y : Tilt.Data W φ m' q.L B J (4*A) rates e H)
    (hL : 0 < q.L) (hR : 0 < R) (ha : 0 < A) (htop : T < 4*A)
    (hJ : Method.Half.threshold φ q.L B A < J) (hj : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) (hp : q.SinglePath u) :
    q.Caps φ W B s' m' u R J (4*A) := by
  obtain ⟨U,ht⟩ := y.seeds s'.half
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s'.half.setup m'.half.width.B)
  obtain ⟨V,hu'⟩ := eventually_atTop.mp
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3))))
  let T₀ := max (max U D) V
  obtain ⟨F,hF⟩ := hs s'
  obtain ⟨G,hG⟩ := eventually_atTop.mp (Shield.fits s'.setup m'.width.B)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (y.near_mass htop hJ)
  constructor
  · filter_upwards [(x 1 zero_lt_one).terminal y (by positivity) htop hL hj history hs R] with i hi
    exact fun b hb hn r => (hi b hb hn r).1
  · filter_upwards [h.recorded,hp.guard hR,Guard.range q u s'.beta,
      (x R hR).probe hctrl history hR,Seed.record_limit T₀,Seed.record_limit (max (max F G) M)]
      with j hj hg hu hc hN hN'
    filter_upwards [hj,hg,hu,hc,hN,hN'] with i hi hg hu hc hN hN'
    intro b hb k hk x p hv
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    have h₁ := Seed.recorded_principal p h₀.1
    by_cases hz : q.trackMass align i x k = p.c
    · obtain ⟨h₂,h₃⟩ := max_le_iff.mp (hN k hk)
      have he := (ht _ (max_le_iff.mp h₂).1 p.i hl' hh' p.size.strength).1
      exact Method.Half.one_check m' W φ ha hJ y.close p (p.i.y*Real.sqrt p.G.det/scale k-1)
        (hl'.trans hh') h₁ he (hd _ (max_le_iff.mp h₂).2 p.i hl')
        (hu' _ (h₃.trans hl')) (hi b hb k hk hv hz)
    obtain ⟨c,hm,hdist,hr⟩ := hc b hb k hk hz
    obtain ⟨h₂,h₃⟩ := max_le_iff.mp (hN' k hk)
    have he := (hF _ (max_le_iff.mp h₂).1 p.i hl' hh' p.size.strength).1
    have hs' (r : Seed.Mesh s'.setup (scale k) (Seed.micro (q.L+1) B p.i)) :=
      hM _ h₃ p r he (hG _ (max_le_iff.mp h₂).2 p.i hl') h₁ c hm hdist
    unfold Tilt.course at hs'
    rw [p.size.length] at hs'
    exact ⟨(hs' he.grid_exists.some (hr _ _)).1,fun hn r => (hs' r (hr hn r)).2⟩

end Critical.Trajectory.Chart
