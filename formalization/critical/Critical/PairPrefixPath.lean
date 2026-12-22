import Critical.PairPrefixClock

/-! Running the scalar clock uniformly before the tested interval.
The hypotheses do not include a second-moment bound. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure CapPrefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J : ℝ) (rates : Contact.Rates)
    (b : Visit (law P : Measure (Space Ω)) scope) : Prop where
  record : AdmissibleRecord W φ q m L B J b.p
  cap : withinCap b.p P (rates.height φ β J * (coupling b.p.i.strength b.p.i.ε)^2) b.j
  safe : priorSafe b.p P b.j

theorem MeanControl.retained_bare (h : MeanControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CapPrefix W φ L B J rates (v n)) :
    ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Bare := by
  obtain ⟨K,hK,hs⟩ := Visit.Retained.Peel.ready W φ m (L+1) B hm hmv
    e.strength e.top hu e.rate zero_le_one
  have hd := fun n => (ha n).record
  filter_upwards [hl.eventually hs,hl.eventually (h.first hK),
    seed_height (le_refl 3) hb hl hd,seed_height (by decide : 3 ≤ 4) hb hl hd,
    hl.eventually_ge_atTop 2] with n he hh h₃ h₄ hl'
  intro r
  have hj := cut_prior hl' r
  obtain ⟨hf,hp⟩ := hh rfl (hd n) r
    (fun j he => (ha n).cap j (he.trans_le hj))
    (fun j he => (ha n).safe j (he.trans hj))
  exact he r (hd n).origin rfl hp (h₃ r) (h₄ r) hf

theorem mass_of_bare (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) (step : ∀ n, (v n).Retained)
    (hm : m.Profiles) (hmv : MovingProbes m) (hb : ∀ᶠ n in atTop, (step n).Bare) :
    MassData step := by
  obtain ⟨r⟩ := AdmissibleRecord.reference hl ha
  have d : BareSources W φ (L+1) B step := by
    refine ⟨|J| *(2*Real.pi)^2,?_⟩
    filter_upwards [OffBall.Source.Boot.size_record hl ha,hb] with n hc he
    obtain ⟨c,hc,_,hu⟩ := hc
    exact ⟨⟨c,hc,hu⟩,he⟩
  exact (d.anchors hm hmv hl r).mass (fun n => (ha n).origin) hl r.near
    (fun n => by rw [r.symbol]; rfl) r.clock

def scalarCeiling (β : ℝ) := 6*Real.pi^2/β + 1

theorem MeanControl.retained_scalar (h : MeanControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B)
    (scope : Course (Space Ω) m → Prop) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → CapPrefix W φ L B J rates b → ∀ r : b.Retained,
      r.Bare ∧ N*ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤ scalarCeiling β := by
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ CapPrefix W φ L B J rates b ∧ ∃ r : b.Retained,
      ¬ (r.Bare ∧ b.p.i.length * ProbabilityTheory.variance (Kernel.constant r.effective) μ₀ ≤
          scalarCeiling β) := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn b he h₀ r => ?_⟩
    subst N
    exact not_not.mp fun h'' => h' ⟨b,hn,h₀,r,h''⟩
  choose v hn ha step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hr := fun n => (ha n).record
  have he := h.retained_bare hu hm hmv hb hl ha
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
