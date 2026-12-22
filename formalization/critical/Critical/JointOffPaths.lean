import Critical.JointOffVisit

/-! The off-ball projection and compactness argument yields uniform
positive constants for the conditional small-ball estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {β L B J H : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop}

def Paths (h : CloudPaths W φ m L B scope J) (H : ℝ) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (κ : ℕ → ℝ)
    (A : ℕ → Set (Space Ω)), Tendsto (length v) atTop atTop → Tendsto κ atTop (𝓝 0) →
    (∀ n, (v n).Trusted) → (∀ n, Shrink W φ (v n) (A n) (κ n)) →
    ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧ Nonempty (Reference (v ∘ ρ)) ∧
      ∃ (F : ℕ → EuclideanRealL2) (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)),
      (∀ k, Cheap (supply P) (length (v ∘ ρ)) H (bad k)) ∧
      Exterior (supply P) (length (v ∘ ρ)) H (A ∘ ρ) X ∧
      Observed (v := v ∘ ρ) (fun n => h.origin _ (v (ρ n)).allowed) F X bad J

variable {h : CloudPaths W φ m L B scope J}

theorem Paths.forbid (a : Paths h H) (hH : 0 ≤ H) (hc : Clipping W φ H B)
    (ht : TalentiSharpSobolev4) (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ κ > 0, ∃ T : ℝ, ∀ (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)),
      T ≤ v.p.i.length → ¬ Trial W φ v A κ κ H := by
  by_contra! hfail
  let κ (n : ℕ) := 1/(n+1:ℝ)
  have hk : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v A hv hd using fun n : ℕ => hfail (κ n) (by unfold κ; positivity) n
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  obtain ⟨ρ,hρ,⟨r⟩,F,X,bad,hb,hx,ho⟩ := a v κ A hl hk (fun n => (hd n).1)
    (fun n => (hd n).2.1)
  have hu : Occupied (supply P) (length (v ∘ ρ)) (κ ∘ ρ) H (A ∘ ρ)
      (fun n => (v (ρ n)).site.relaxed) :=
    ⟨hl.comp hρ.tendsto_atTop,hk.comp hρ.tendsto_atTop,
      fun n => (hd (ρ n)).2.2.1,fun n => (hd (ρ n)).2.2.2⟩
  exact hu.impossible (fun _ => Set.Subset.rfl) hH r
    (fun n => h.origin _ (v (ρ n)).allowed) (fun n => (hd (ρ n)).1)
    hc h.family.some hx hb ho ht hh hj hJ

theorem Paths.uniform (a : Paths h H) (hH : 0 ≤ H) (hc : Clipping W φ H B)
    (ht : TalentiSharpSobolev4) (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ κ > 0, ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (b : Mesh q.setup N (micro L B i)), T ≤ i.length →
      scope (physical W φ m L B N i c x hG hn b) → m.SmallInput W φ i b hn hG c κ κ H := by
  obtain ⟨κ,hκ,T,hT⟩ := a.forbid hH hc ht hh hj hJ
  obtain ⟨U,hU⟩ := (h.induction ht hh hj hJ).uniform
  refine ⟨κ,hκ,max T U,?_⟩
  intro N i c x G hG hn b hL hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  by_contra hfail
  obtain ⟨v,A,hv,ha⟩ := failed W φ hp (hU _ hp h₂) hfail
  exact hT v A (hv.symm ▸ h₁) ha

end Critical.Shield.Alarm.OffBall
