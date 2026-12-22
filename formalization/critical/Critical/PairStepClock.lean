import Critical.PairStep
import Critical.PairPostComplete

/-! The retained clock ends strictly before the active mesh interval.
Its variance estimate therefore uses only the completed part of the course. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairStepClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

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

theorem MeanUpTo.mono {j : ℕ} {x k : ℝ} (h : MeanUpTo a P j x K e) (hk : k ≤ K) :
    MeanUpTo a P j x k e := by
  have H (i : ℕ) (y : ℝ) (hh : PeelPoints a P i y e.f e.z K e.c) :
      PeelPoints a P i y e.f e.z k e.c := by
    intro z hz a b hd
    exact hh z hz a b (hd.trans (mul_le_mul_of_nonneg_right hk (by positivity)))
  exact ⟨fun i hi y hy => (h.past i hi y hy).imp_right (H i y),
    fun y hy hu => (h.present y hy hu).imp_right (H j y)⟩

def PriorMean (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (K : ℝ) (e : TailRange) : Prop :=
  ∀ i < j, ∀ y ∈ a.r.arc i,
    MeanBound a P i y (coupling a.i.strength a.i.ε) ∧ PeelPoints a P i y e.f e.z K e.c

theorem PriorMean.first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s},
      b.p.i.length = N → AdmissibleRecord W φ q m L B J b.p → ∀ r : b.Retained,
      ∀ {K e}, PriorMean b.p P b.j K e → r.FirstPrice ∧ r.Peel e.f e.z K e.c := by
  filter_upwards [low_quotas 1,eventually_ge_atTop (2:ℝ)] with N hq hn
  intro s b he ha r K e hp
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


def PreparedVisit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J K : ℝ) (e : TailRange)
    (b : Visit (law P : Measure (Space Ω)) scope) : Prop :=
  AdmissibleRecord W φ q m L B J b.p ∧ PriorMean b.p P b.j K e

theorem prior_scalar (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ) (hu : e.z ≤ 1)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (scope : Course (Space Ω) m → Prop) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → PreparedVisit W φ L B J K e b → ∀ r : b.Retained,
      Real.log N ≤ r.logRadius (r.k+1)-r.logRadius 0 →
      loadAt μ₀ (courseField b.p r.k (cutPoint b)) 2 (cutPoint b) ≤
        (scalarCeiling β+1)/N := by
  obtain ⟨K,hK,hready⟩ := Visit.Retained.Peel.ready W φ m (L+1) B hm hmv
    e.strength e.top hu e.rate zero_le_one
  refine ⟨K,hK,?_⟩
  suffices hh : ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → PreparedVisit W φ L B J K e b → ∀ r : b.Retained,
      r.Bare ∧ N*ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤ scalarCeiling β by
    filter_upwards [hh] with N hn
    intro b he hp r ht
    subst N
    obtain ⟨hr,hs⟩ := hn b rfl hp r
    exact retained_pair hp.1.origin r hr ht hs
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ PreparedVisit W φ L B J K e b ∧ ∃ r : b.Retained,
      ¬ (r.Bare ∧ b.p.i.length * ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤
          scalarCeiling β) := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn b he h₀ r => ?_⟩
    subst N
    exact not_not.mp fun h'' => h' ⟨b,hn,h₀,r,h''⟩
  choose v hn ha step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hr := fun n => (ha n).1
  have he : ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Bare := by
    filter_upwards [hl.eventually hready,hl.eventually (PriorMean.first W φ m L B J),
      seed_height (le_refl 3) hb hl hr,seed_height (by decide : 3 ≤ 4) hb hl hr]
      with n he hh h₃ h₄
    intro r
    obtain ⟨hf,hp⟩ := hh rfl (hr n) r (ha n).2
    exact he r (hr n).origin rfl hp (h₃ r) (h₄ r) hf
  have hd := mass_of_bare hl hr step hm hmv (he.mono fun n h' => h' (step n))
  have hm' : ∀ n, Alarm.margin v n ∈ Icc (β/3) (1+2*β/1000) :=
    fun n => (hr n).origin.regular.margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,ht⟩ := isCompact_Icc.tendsto_subseq hm'
  have hβ := q.setup.beta
  have hp := lt_of_lt_of_le (by positivity : 0 < β/3) hM.1
  have hmass : MassData (b := v ∘ ρ) (fun n => step (ρ n)) := by
    obtain ⟨G,δ,hG,hδ,hd⟩ := hd
    exact ⟨G ∘ ρ,δ ∘ ρ,hG.comp hρ.tendsto_atTop,hδ.comp hρ.tendsto_atTop,
      hρ.tendsto_atTop.eventually hd⟩
  have hv := Visit.Retained.mass (b := v ∘ ρ) (fun n => step (ρ n))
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
