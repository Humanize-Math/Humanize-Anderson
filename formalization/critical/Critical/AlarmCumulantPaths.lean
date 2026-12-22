import Critical.AlarmProfilePaths
import Critical.AlarmAnchored

/-! First-exit induction with physical anchored marginal estimates
and the actual mean and variance dynamics on each retained prefix. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}

structure CumulantPaths (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      Matched (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, Matched (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem CumulantPaths.paths (a : CumulantPaths W φ m L B scope J) :
    ProfilePaths W φ m L B scope J := by
  refine ⟨a.origin,a.family,a.initial,?_⟩
  intro v M hl hm hp hs ht step
  obtain ⟨⟨⟨r⟩,d⟩,u⟩ := a.later v M hl hm hp hs ht step
  refine ⟨⟨⟨r⟩,d.mass (fun n => a.origin _ (v n).allowed) hl r.near ?_ r.clock⟩,u⟩
  intro n
  rw [r.symbol]
  rfl

theorem CumulantPaths.induction (a : CumulantPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    Induction (law P : Measure (Space Ω)) scope := a.paths.induction hT hH hj hJ

theorem CumulantPaths.uniform (a : CumulantPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG ∧
        ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) j, j < r.k →
          ∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
            (m.loose W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
              ((r.tiles j).center u)) ≤ deviation i x (micro L B i) (r.t (j+1)) :=
  a.paths.uniform hT hH hj hJ

end Critical.Shield.Alarm
