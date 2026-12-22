import Critical.ChartStay
import Critical.StayProbe
import Critical.StayWaves

/-!
# First contact along the recorded chart

The starting point can fail outside the physical mass box. At a later
failure the upper point can instead meet the interior cap. All tests are
performed on its original white noise space. An abstract condition T
allows the interior construction to be supplied at the level of the
effective equations, independently of the physical estimates.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
universe v

/-- Small couplings uniformly over all points at the given length.
There is no requirement that the recorded coupling be critical. -/
theorem small_coupling {A : ℝ → Prop} (h : ∀ᶠ g : ℝ in 𝓝[>] 0, A g) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Record.Corridor N i → A (coupling i.strength i.ε) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [eventually_gt_atTop ((2*Real.pi/r)^2)] with N hN
  intro i hi
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hs : 2*Real.pi/r < Real.sqrt i.length := by
    rw [hi.length]
    exact (Real.lt_sqrt (by positivity)).mpr hN
  have hgr : g < r := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr i.length_pos)).mpr
    rw [mul_comm]
    exact hi.strength.trans_lt ((div_lt_iff₀ hr).mp hs)
  exact h (show g ∈ Metric.ball (0:ℝ) r ∩ Set.Ioi 0 from
    ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hg] using hgr,hg⟩)

theorem terminal_small_coupling {u : ℝ} {A : ℝ → Prop} (h : ∀ᶠ g : ℝ in 𝓝[>] 0, A g) :
    ∀ᶠ i in Cutoff.approach u, A (coupling i.strength i.ε) := by
  filter_upwards [Outer.terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually (small_coupling h)] with i hi hr
  exact hr i hi

variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)
  (T : UnitTorusL2 → (Ω → UnitTorusOperator) → ℝ → ℝ → ℝ → Prop)

/-- The threshold and the two separate corrector estimates are on the
physical operator, before any use of its random inverse. -/
def OuterStart (i : Cutoff) (c : ℝ) (f : UnitTorusL2) (J K : ℝ) : Prop :=
  (J+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1| ∧
  ∀ b : Outer.Probe f, (Outer.scalar φ W i).Estimates b (P : Measure Ω) J K

def OuterRecord {N L : ℝ} (p : Record.Point N L) (f : UnitTorusL2) (J K : ℝ) : Prop :=
  (J+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| ∧
  ∀ b : Outer.Probe f, (Outer.record φ W p).Estimates b (P : Measure Ω) J K

/-- The gap parameter δ and the constants are chosen before making
the error of the contour estimate small. No size estimate of a
resolvent entry appears in either alternative at the outer boundary. -/
def Contacts : Prop :=
  ∀ f : UnitTorusL2, RealProbe f → ∃ C K J δ : ℝ,
    0 < C ∧ 0 < K ∧ 0 ≤ J ∧ 0 < δ ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      let d := q.model φ W
      let c := parameter d i a
      (¬ Alive d i a i.last → OuterStart φ W i c f J K) ∧
      ∀ l, j ≤ l → l < i.last → Alive d i a (l+1) →
        ¬ Through d φ W C i a l →
        if l+1 = i.last then
          OuterStart φ W i c f J K ∨
            T f (inverse φ W i c) (coupling i.strength i.ε) K δ
        else
          let p := q.point (l+1) (q.record i c (l+1))
          OuterRecord φ W p f J K ∨ T f (RecordContour.original p φ W) p.g K δ

variable {q φ W u T}

/-- A uniform small-coupling bound suffices at both kinds of upper
vertices, even when the last partial interval has zero length. -/
theorem Contacts.of_small (h : q.Contacts φ W u T)
    (ht : ∀ f : UnitTorusL2, RealProbe f → ∀ K δ : ℝ, 0 < K → 0 < δ →
      ∀ ε > 0, ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R,
        T f R g K δ → ResidualExit P R f ε) :
    PhysicalStays (q.model φ W) φ W u := by
  intro f hf
  obtain ⟨b⟩ := Outer.probe hf
  obtain ⟨C,K,J,δ,hC,hK,_,hδ,hj⟩ := h f hf
  refine ⟨C,hC,fun ε he => ?_⟩
  have hi := ht f hf K δ hK hδ ε he
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (scale_tendsto.eventually ((Outer.recorded φ W f K he).and (small_coupling hi)))
  filter_upwards [hj,eventually_ge_atTop m] with j hj' hmj
  filter_upwards [hj',Outer.initial (u := u) φ W f K he,
    terminal_small_coupling (u := u) hi] with i h₀ h₁ h₂
  intro hs a
  let d := q.model φ W
  let c := parameter d i a
  have first (hx : OuterStart φ W i c f J K) : InitialResidual φ W i c f ε :=
    h₁ b J c (hx.2 b) hx.1
  obtain ⟨hstart,hstep⟩ := h₀ hs a
  refine ⟨fun h => first (hstart h),?_⟩
  intro l hjl hl ha hfail
  have hr := hstep l hjl hl ha hfail
  rw [lawAt,lawHomeo.apply_symm_apply]
  by_cases hk : l+1 = i.last
  · have hn : ¬ l+1 < (q.model φ W).last i := not_lt.mpr hk.ge
    rw [if_neg hn]
    refine ⟨Ω,inferInstance,P,inverse φ W i c,
      (kernel_measurable φ W i c).aemeasurable,rfl,?_⟩
    rw [if_pos hk] at hr
    exact hr.elim (fun hx => (first hx).exit) (h₂ _)
  · have hl' : l+1 < (q.model φ W).last i := lt_of_le_of_ne (Nat.succ_le_of_lt hl) hk
    rw [if_pos hl']
    rw [if_neg hk] at hr
    let p := q.point (l+1) (q.record i c (l+1))
    obtain ⟨ho,hu⟩ := hm (l+1) (hmj.trans (hjl.trans (Nat.le_succ l)))
    rcases hr with hx | hx
    · exact (ho p b J (hx.2 b) hx.1).sampled
    · exact ⟨Ω,inferInstance,P,RecordContour.original p φ W,
        (p.original_measurable φ W).aemeasurable,p.original_law φ W,hu p.i p.size _ hx⟩


/-- The gap and local estimates can be checked in the effective
model. Taking the two small-coupling tails together gives one
threshold, valid throughout the path. -/
theorem Contacts.physical (h : q.Contacts φ W u T)
    (ht : ∀ f : UnitTorusL2, RealProbe f → ∀ K δ : ℝ, 0 < K → 0 < δ →
      ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, T f R g K δ → ∃ d, Nonempty (Interior P d R f g K)) :
    PhysicalStays (q.model φ W) φ W u := by
  apply h.of_small
  intro f hf K δ hK hδ ε he
  filter_upwards [ht f hf K δ hK hδ,
    interior_small (Q := P) hf hK.le he] with g hg hr
  intro R hR
  obtain ⟨d,⟨p⟩⟩ := hg R hR
  exact hr p


end Critical.Trajectory.Chart
