import Critical.AlarmHalfMotion

/-! A common increase of the admissible height does not change any
path, radius, or event appearing in the comparison. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltScopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  (u : ℝ)



variable {q φ W B s m u d mesh align}
    {U V : Alarm.Course (Space Ω) m → Prop}
    {R J A A₁ x C a σ ρ δ κ r N : ℝ} {p z : ℕ → Record.Box}
    {i : Cutoff} {j f k : ℕ}

theorem domain_rise (h : A ≤ A₁) (p : Alarm.Course (Space Ω) m)
    (hp : Method.Half.Domain W φ m q.L B J A p) :
    Method.Half.Domain W φ m q.L B J A₁ p :=
  ⟨fun l hl he t ht => (hp.1 l hl he t ht).trans_le
    (mul_le_mul_of_nonneg_right h p.i.variance_pos.le),hp.2⟩

theorem OffMass.mono {p : Record.Point N q.L}
    {hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))}
    {hn : 0 < (⌊p.i.length⌋₊:ℝ)}
    (h : q.OffMass φ W d B s m mesh p j hr hn U x ρ R a f)
    (e : ∀ t, U t → V t) :
    q.OffMass φ W d B s m mesh p j hr hn V x ρ R a f :=
  ⟨fun c hc => ⟨fun l r => e _ ((h.1 c hc).1 l r),(h.1 c hc).2⟩,h.2⟩

theorem OffCross.mono
    (h : q.OffCross φ W d B s m mesh U align p z k j ρ A N σ a f)
    (e : ∀ t, U t → V t) :
    q.OffCross φ W d B s m mesh V align p z k j ρ A N σ a f :=
  ⟨fun hr hn => (h.1 hr hn).mono e,h.2⟩

theorem OffOriginal.mono (h : q.OffOriginal φ W d B s m mesh U i x j C a f)
    (e : ∀ t, U t → V t) :
    q.OffOriginal φ W d B s m mesh V i x j C a f :=
  ⟨fun hi hx hr hn => (h.1 hi hx hr hn).mono e,h.2⟩

theorem OffAdjacent.mono (h : q.OffAdjacent φ W d B s m mesh U align i x j C a f)
    (e : ∀ t, U t → V t) :
    q.OffAdjacent φ W d B s m mesh V align i x j C a f :=
  ⟨h.1,h.2.1.mono e,h.2.2.1.mono e,fun hj => (h.2.2.2 hj).mono e⟩

theorem OffStep.mono
    (h : q.OffStep φ W d B s m mesh U align p z j A δ ρ κ C r σ a f)
    (e : ∀ t, U t → V t) :
    q.OffStep φ W d B s m mesh V align p z j A δ ρ κ C r σ a f := by
  refine ⟨h.1,fun hb => ?_,fun hb => ?_⟩
  · obtain ⟨hmass,hx,hz⟩ := h.2.1 hb
    exact ⟨hmass,hx.mono e,hz.mono e⟩
  · obtain ⟨hmass,he,hd⟩ := h.2.2 hb
    exact ⟨hmass,he,hd.mono e⟩

theorem OffSteps.mono (h : q.OffSteps φ W d B s m mesh align u U R)
    (e : ∀ t, U t → V t) :
    q.OffSteps φ W d B s m mesh align u V R := by
  obtain ⟨C,a,f,hC,steps⟩ := h
  refine ⟨C,a,f,hC,?_⟩
  filter_upwards [steps] with j hj
  filter_upwards [hj] with i hi
  intro hready b hb x hx
  obtain ⟨hf,hu⟩ := hi hready b hb hx
  refine ⟨hf,?_⟩
  intro l hjl hli hl hv
  obtain ⟨h₁,h₂,h₃⟩ := hu l hjl hli hl hv
  exact ⟨h₁,h₂.mono e,h₃⟩

theorem OffPairs.mono (h : q.OffPairs φ W d B s m mesh align u U R σ)
    (e : ∀ t, U t → V t) :
    q.OffPairs φ W d B s m mesh align u V R σ := by
  obtain ⟨A,δ,ρ,κ,C,r,w,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hh⟩ := h
  refine ⟨A,δ,ρ,κ,C,r,w,f,hA,hδ,hρ,hρ',hκ,hC,hr,hs,?_⟩
  filter_upwards [hh] with j hj
  filter_upwards [hj] with t hp'
  exact fun b c hb hc => (hp' b c hb hc).mono e

end Critical.Trajectory.Chart
