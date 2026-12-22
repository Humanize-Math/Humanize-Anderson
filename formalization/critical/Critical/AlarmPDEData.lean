import Critical.AlarmIdentified
import Critical.AlarmMassSharp

/-! Data on the two physical branches. Both the raw field and the
retained linear statistics are tested about the actual site. In
particular the center may change along a selected sequence. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M J : ℝ}

def siteRaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (f g : ℕ → Endpoint) (n : ℕ) (ω : Space Ω) (j : ℕ) :=
  let i := (v n).p.i
  rawTest (coupling i.strength i.ε)
    (Endpoint.diagonal f g (fun j => (v j).radius_pos) n j)
    (Record.Point.translateField (-(v n).site.z) (Resampling.field φ (Seed.copy W 0) i ω))

def Signs.siteX (d : Signs v M step) (n : ℕ) (ω : Space Ω) (j : ℕ) :=
  let T := torusTranslationIsometry (v n).site.z
  (step n).centered (T (d.F n j)) (T (d.G n j)) ω

structure Reference (v : ℕ → Visit (law P : Measure (Space Ω)) scope) where
  G : ℕ → KineticMatrix
  cube : ∀ n, matrixCube (G n) (1/8)
  near : Tendsto G atTop (𝓝 1)
  symbol : ∀ n, (v n).p.a = matrixHeat (G n) (cube n)
  clock : ∀ n, (v n).p.x = (v n).p.i.y*Real.sqrt (G n).det/length v n-1

theorem Reference.matrices (a : Reference v) : Matrices v :=
  ⟨a.G,a.cube,a.near,a.symbol⟩

def Expenses (r : Reference v) (hr : ∀ n, (v n).p.Origin W φ L B)
    (step : ∀ n, (v n).Retained) : Prop :=
  ∃ (K : ℝ) (p : ℕ), ∀ᶠ n in atTop, (step n).Checks (hr n)
    (coefficient (r.G n)) (Mass.rate K p (length v n)/length v n)

theorem Expenses.calibrated {r : Reference v} {hr : ∀ n, (v n).p.Origin W φ L B}
    (h : Expenses r hr step) : Calibrated step := by
  obtain ⟨K,p,h⟩ := h
  exact ⟨r.G,K,p,r.near,h.mono fun n hn => ⟨r.clock n,hn.inputs.bounds⟩⟩

structure PDEPaths (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      Identified (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (∃ r : Reference v, Expenses r (fun n => origin _ (v n).allowed) step) ∧
        ∃ e : Signs v M step, Identified (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

end Critical.Shield.Alarm

