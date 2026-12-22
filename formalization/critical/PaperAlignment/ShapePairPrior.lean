import PaperAlignment.ShapeAlarmReady
import PaperAlignment.ShapeAlarmMass
import Critical.PairStepClock

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart (segment)
open scoped FixedMass NNReal InnerProductSpace
local instance segBadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


theorem PriorMean.segment_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s},
      b.p.i.length = N → AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J b.p → ∀ r : b.Retained,
      ∀ {K e}, PriorMean b.p P b.j K e → r.FirstPrice ∧ r.Peel e.f e.z K e.c := by
  filter_upwards [low_quotas 1,eventually_ge_atTop (2:ℝ)] with N hq hn
  intro t₀ ht₀ s b he ha r K e hp
  subst N
  have hc := (hq ha.corridor).1
  have H (j : ℕ) (hj : j ≤ r.k) (x : ℝ)
      (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      MeanBound b.p P j x (coupling b.p.i.strength b.p.i.ε) ∧ PeelPoints b.p P j x e.f e.z K e.c :=
    hp j (hj.trans_lt (cut_prior hn r)) x (scan_arc (hj.trans r.prior) (retained_arc r hj hx))
  constructor
  · intro j hj x hx
    have hh := (H j hj x hx).1.first
    rw [retained_field ha.origin r hj hx] at hh
    rw [cost_first_zero]
    exact hh.trans hc
  · intro j hj x hx
    have hh := (H j hj x hx).2
    rw [PeelPoints,retained_field ha.origin r hj hx] at hh
    exact hh

open PointCut.Look (OnSegment)

/-- The retained initial segment has its limiting variance data along
every varying sequence of profiles on the chord. -/
def SegmentMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) : Prop :=
  ∀ {χ : ℕ → UnitTorusMollifier} {scope : Course (Space Ω) m → Prop}
    {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {J : ℝ},
    OnSegment χ φ ψ → Tendsto (length v) atTop atTop →
    (∀ n, AdmissibleRecord W (χ n) q m L B J (v n).p) → ∀ step : ∀ n, (v n).Retained,
      (∀ᶠ n in atTop, (step n).Bare) → MassData step

theorem segment_prior_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hu : e.z ≤ 1)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hMass : SegmentMass W φ ψ m L B)
    (scope : Course (Space Ω) m → Prop) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1), ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → PreparedVisit W (segment φ ψ t ht) L B J K e b → ∀ r : b.Retained,
      Real.log N ≤ r.logRadius (r.k+1)-r.logRadius 0 →
      loadAt μ₀ (courseField b.p r.k (cutPoint b)) 2 (cutPoint b) ≤
        (scalarCeiling β+1)/N := by
  obtain ⟨K,hK,hready⟩ := Visit.Retained.Peel.segment_ready W φ ψ m (L+1) B hm hmv
    e.strength e.top hu e.rate zero_le_one
  refine ⟨K,hK,?_⟩
  suffices hh : ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1), ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → PreparedVisit W (segment φ ψ t ht) L B J K e b → ∀ r : b.Retained,
      r.Bare ∧ N*ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤ scalarCeiling β by
    filter_upwards [hh] with N hn
    intro t ht₀ b he hp r ht
    subst N
    obtain ⟨hr,hs⟩ := hn ht₀ b rfl hp r
    exact retained_pair hp.1.origin r hr ht hs
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ PreparedVisit W (segment φ ψ t ht) L B J K e b ∧ ∃ r : b.Retained,
      ¬ (r.Bare ∧ b.p.i.length * ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤
          scalarCeiling β) := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn t ht b he h₀ r => ?_⟩
    subst N
    exact not_not.mp fun h'' => h' ⟨t,ht,b,hn,h₀,r,h''⟩
  choose t ht v hn ha step hs using bad
  have hχ : OnSegment (fun n => segment φ ψ (t n) (ht n)) φ ψ := fun n => ⟨t n,ht n,rfl⟩
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hr := fun n => (ha n).1
  have he : ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Bare := by
    filter_upwards [hl.eventually hready,hl.eventually (PriorMean.segment_first W φ ψ m L B J),
      segment_seed_height (le_refl 3) hb hχ hl hr,segment_seed_height (by decide : 3 ≤ 4) hb hχ hl hr]
      with n he hh h₃ h₄
    intro r
    obtain ⟨hf,hp⟩ := hh (ht n) rfl (hr n) r (ha n).2
    exact he (ht n) r (hr n).origin rfl hp (h₃ r) (h₄ r) hf
  have hd := hMass hχ hl hr step (he.mono fun n h' => h' (step n))
  have hm' : ∀ n, Alarm.margin v n ∈ Icc (β/3) (1+2*β/1000) :=
    fun n => (hr n).origin.regular.margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,ht⟩ := isCompact_Icc.tendsto_subseq hm'
  have hβ := q.setup.beta
  have hp := lt_of_lt_of_le (by positivity : 0 < β/3) hM.1
  have hmass : MassData (b := v ∘ ρ) (fun n => step (ρ n)) := by
    obtain ⟨G,δ,hG,hδ,hd⟩ := hd
    exact ⟨G ∘ ρ,δ ∘ ρ,hG.comp hρ.tendsto_atTop,hδ.comp hρ.tendsto_atTop,
      hρ.tendsto_atTop.eventually hd⟩
  have hv := Visit.Retained.vary_mass (b := v ∘ ρ) (fun n => step (ρ n))
    (fun n => (hr (ρ n)).origin) (hl.comp hρ.tendsto_atTop) ht hp hmass
  have hc : Alarm.variance M < scalarCeiling β := by
    have hu := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*Real.pi^2)
      (by positivity : 0 < β/3) hM.1
    unfold Alarm.variance scalarCeiling
    linarith only [hu,show 2*Real.pi^2/(β/3) = 6*Real.pi^2/β by ring]
  obtain ⟨n,h₁,h₂⟩ := ((hρ.tendsto_atTop.eventually he).and
    (hv.eventually (ge_mem_nhds hc))).exists
  exact hs (ρ n) ⟨h₁ _,h₂⟩



end Critical.Shield.Method
