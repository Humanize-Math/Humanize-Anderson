import PaperAlignment.PrefixMarkReading

/-! A single compactness argument for the first and all subsequent arcs.
The marked reference may be evaluated anywhere within one log unit. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance prefixMarkUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
variable {x : ℝ}

open Alarm.Mass Set OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {t : ℝ}

local notation "Visit₀" => Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)

theorem mark_uniform_test
    (Q : Visit₀ → Prop) (F : Visit₀ → ℝ)
    (hs : ∀ (v : ℕ → Visit₀), Tendsto (length v) atTop atTop → (∀ n, Q (v n)) →
      ∀ x M : ℝ, Tendsto (fun n => (v n).p.x) atTop (𝓝 x) →
      Tendsto (margin v) atTop (𝓝 M) → 0 < M →
      Tendsto (F ∘ v) atTop (𝓝 (Mark.scalarJ x M))) :
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ b : Visit₀, b.p.i.length = N → Q b →
      ∀ t : ℝ, |t-b.p.r.logPoint (b.j+1)| ≤ 1 →
      |F b - Mark.scalarJ b.p.x (prefixCoordinate b.p t)| < ε := by
  intro ε hε
  classical
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ (b : Visit₀) (t : ℝ),
      (n:ℝ) ≤ b.p.i.length ∧ Q b ∧ |t-b.p.r.logPoint (b.j+1)| ≤ 1 ∧
      ε ≤ |F b - Mark.scalarJ b.p.x (prefixCoordinate b.p t)| := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn b he hq t ht => ?_⟩
    exact lt_of_not_ge fun hge => h' ⟨b,t,hn.trans_eq he.symm,hq,ht,hge⟩
  choose v t hn ha ht hbad using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have hbox : ∀ n, ((v n).p.x,Alarm.margin v n) ∈
      (Icc (-(2*β/1000)) (2*β/1000)) ×ˢ (Icc (β/3) (1+2*β/1000)) := by
    intro n
    have ho : (v n).p.Origin W φ (L+1) B := (v n).allowed
    exact ⟨abs_le.mp ho.clock,ho.regular.margin _ (v n).inside⟩
  obtain ⟨⟨x,M⟩,hM,ρ,hρ,hd⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hbox
  have hp := lt_of_lt_of_le (div_pos q.beta (by norm_num : (0:ℝ) < 3)) hM.2.1
  have hl' : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp hρ.tendsto_atTop
  have hx : Tendsto (fun n => ((v ∘ ρ) n).p.x) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hd
  have hm : Tendsto (margin (v ∘ ρ)) atTop (𝓝 M) := (continuous_snd.tendsto _).comp hd
  have hc := mark_near_limit hl' hx hm hp (s := t ∘ ρ) (fun n => ht (ρ n))
  have he := ((hs (v ∘ ρ) hl' (fun n => ha (ρ n)) x M hx hm hp).sub hc).abs
  rw [sub_self,abs_zero] at he
  obtain ⟨n,hlt⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (hbad (ρ n))) hlt

end Critical.Shield.Method
