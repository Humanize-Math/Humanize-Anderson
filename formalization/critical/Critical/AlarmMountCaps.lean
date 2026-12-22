import Critical.AlarmMountPins

/-! The auxiliary mesh observation and the open-segment comparison
lead to the same mass estimate, on all meshes. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmMountCapsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Exceptional.caps {K : ℕ} (h : q.Exceptional φ W B s' m' align u R T)
    (hcenter : Vary.Batch.Centers q φ W m' B u T K)
    (x : ∀ U : ℝ, 0 < U →
      q.OffSteps φ W d B s' m' mesh align u (Method.Half.Domain W φ m' q.L B J (4*T)) U)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (y : Tilt.Data W φ m' q.L B J (4*A) rates e H)
    (hL : 0 < q.L) (hR : 0 < R) (ha : 0 < T) (htop : 4*T < 4*A)
    (hT : Method.Half.threshold φ q.L B T < J)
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
  · filter_upwards [(x 1 zero_lt_one).terminal y (by linarith only [ha,htop]) htop hL hj history hs R] with i hi
    exact fun b hb hn r => (hi b hb hn r).1
  · filter_upwards [h.all hcenter (x R hR) hctrl history hR,hp.guard hR,Guard.range q u (half_pos s'.beta),
      (x R hR).probe hctrl history hR,Seed.record_limit T₀,Seed.record_limit (max (max F G) M)]
      with j hj hg hu hc hN hN'
    filter_upwards [hj,hg,hu,hc,hN,hN'] with i hi hg hu hc hN hN'
    intro b hb k hk x p hv
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hk
    have hl' : scale k ≤ p.i.length := p.size.length.ge
    have hh' : p.i.length ≤ 2*scale k := by linarith only [p.size.length,scale_pos k]
    have h₀ := hu x k hl hh (hg b hb k hl hh.le)
    have h₁ := Seed.recorded_principal p h₀.1
    obtain ⟨h₂,h₃⟩ := max_le_iff.mp (hN' k hk)
    have he := (hF _ (max_le_iff.mp h₂).1 p.i hl' hh' p.size.strength).1
    have hfit := hG _ (max_le_iff.mp h₂).2 p.i hl'
    have hw : ∃ c : ℝ, |c| ≤ q.L*Real.exp (2*scale k) ∧ |c-p.c| ≤ Real.sqrt (d.s.β/2) ∧
        RunsIn W φ (Method.Half.Domain W φ m' q.L B J (4*T)) (q.L+1) B (scale k) p.i c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube) := by
      by_cases hz : q.trackMass align i x k = p.c
      · obtain ⟨h₂',h₃'⟩ := max_le_iff.mp (hN k hk)
        have hseed := (ht _ (max_le_iff.mp h₂').1 p.i hl' hh' p.size.strength).1
        exact (hi b hb k hk hv hz).runs ha hT y.close he hfit h₁ hseed
          (hd _ (max_le_iff.mp h₂').2 p.i hl') (hu' _ (h₃'.trans hl')) h₀.2.1 h₀.2.2
      exact hc b hb k hk hz
    obtain ⟨c,hm,hdist,hr⟩ := hw
    have hs' (r : Seed.Mesh s'.setup (scale k) (Seed.micro (q.L+1) B p.i)) :=
      hM _ h₃ p r he hfit h₁ c hm hdist
    unfold Tilt.course at hs'
    rw [p.size.length] at hs'
    exact ⟨(hs' he.grid_exists.some (hr _ _)).1,fun hn r => (hs' r (hr hn r)).2⟩

end Critical.Trajectory.Chart
