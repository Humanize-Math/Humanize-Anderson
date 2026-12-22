import PaperAlignment.PrefixChargeSequence

/-! Uniform version of the first formula in T:prefix. The cap may end at
an arbitrary radius of the current closed arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperChargeUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000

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

variable {i j : ℕ} {u x y g A D : ℝ}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))

variable {M : ℝ}

def VarianceOnArcs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, priorSafe a P j →
    ∀ t ∈ a.r.arc j,
    nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      |N*prefixVariance P a j t - Alarm.variance (prefixCoordinate a t)| < ε

theorem PeelControl.uniform_arc_variance (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    VarianceOnArcs W φ m L B J rates := by
  intro ε hε
  classical
  by_contra hf
  rw [eventually_atTop] at hf
  let S : Course (Space Ω) m → Prop := fun _ => True
  have bad (n : ℕ) : ∃ (b : Visit (law P : Measure (Space Ω)) S) (t : ℝ),
      (n:ℝ) ≤ b.p.i.length ∧ CapPrefix W φ L B J rates b ∧
      t ∈ b.p.r.arc b.j ∧ closeCap b rates φ J t ∧
      ε ≤ |b.p.i.length * prefixVariance P b.p b.j t - Alarm.variance (prefixCoordinate b.p t)| := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn a he hr j hj hs t ht hc => ?_⟩
    subst N
    let b : Visit (law P : Measure (Space Ω)) S :=
      ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hs i hi).safe⟩
    exact lt_of_not_ge fun hge => h' ⟨b,t,hn,⟨hr,hc.1,hs⟩,ht,hc,hge⟩
  choose v t hn ha ht hc hbad using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hm' : ∀ n, Alarm.margin v n ∈ Icc (β/3) (1+2*β/1000) :=
    fun n => (ha n).record.origin.regular.margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,hd⟩ := isCompact_Icc.tendsto_subseq hm'
  have hp := lt_of_lt_of_le (div_pos q.beta (by norm_num : (0:ℝ) < 3)) hM.1
  have hl' : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp hρ.tendsto_atTop
  have ht' (n) : (t ∘ ρ) n ∈ ((v ∘ ρ) n).p.r.arc ((v ∘ ρ) n).j := ht (ρ n)
  have hc' := prefix_coordinate_limit hl' hd ht'
  have hq := h.prefix_variance_limit hu hm hmv hb hl' (fun n => ha (ρ n)) hd hp ht'
    (fun n => hc (ρ n))
  have hs := (hq.sub ((tendsto_const_nhds (x:=2*Real.pi^2)).div hc' hp.ne')).abs
  rw [Alarm.variance,sub_self,abs_zero] at hs
  obtain ⟨n,hlt⟩ := (hs.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (hbad (ρ n))) hlt

end Critical.Shield.Method
