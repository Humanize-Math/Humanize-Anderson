import Critical.AlarmIncrementTests

/-! The activation induction supplied with local moment estimates and
a decomposition on earlier cells. No tail estimate on a nonlinear
increment is required as a hypothesis. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}

structure IncrementPaths (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  bounded : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    ∀ K : ℕ, (∀ n, (v n).j ≤ K) →
      Nonempty (Reference v) ∧ Nonempty (Direct.Start W φ L B v K)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Timing v → Nonempty (Reference v) ∧ Nonempty (Increment.MarkTests v J) ∧
      ∃ b : Schedule v, Increment.OrdinaryTests v b.a b.pos (siteRaw W φ v b.left b.right)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → Timing v →
    ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧ Nonempty (Increment.MarkTests v J) ∧
        ∃ b : Schedule v, Increment.OrdinaryTests v b.a b.pos (b.cutReading step)

theorem IncrementPaths.testing (a : IncrementPaths W φ m L B scope J) :
    TestingPaths W φ m L B scope J where
  origin := a.origin
  family := a.family
  bounded := a.bounded
  initial v M hl hm hp htr hu t := by
    obtain ⟨h,⟨d⟩,s,hc⟩ := a.initial v M hl hm hp htr hu t
    have hr := Faults.ceiling (b := v) (fun n => (a.origin _ (v n).allowed).regular) hm
    exact ⟨h,⟨d.marks t hl hr⟩,s,hc.changes hl hr⟩
  later v M hl hm hp htr hu t step := by
    obtain ⟨h,⟨d⟩,s,hc⟩ := a.later v M hl hm hp htr hu t step
    have hr := Faults.ceiling (b := v) (fun n => (a.origin _ (v n).allowed).regular) hm
    exact ⟨h,⟨d.marks t hl hr⟩,s,hc.changes hl hr⟩

theorem IncrementPaths.induction (a : IncrementPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    Induction (law P : Measure (Space Ω)) scope := by
  exact a.testing.induction hT hH hj hJ

theorem IncrementPaths.uniform (a : IncrementPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG ∧
        ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) j, j < r.k →
          ∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
            (m.loose W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
              ((r.tiles j).center u)) ≤ deviation i x (micro L B i) (r.t (j+1)) := by
  exact a.testing.uniform hT hH hj hJ

end Critical.Shield.Alarm

