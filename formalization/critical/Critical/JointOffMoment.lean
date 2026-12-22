import Critical.JointOffPayments

/-! No exceptional sets are supplied for either projection.
The tests on the selected trajectory use the deterministic bounds
generated from the colored cell moments and the geometric schedule. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {β L B J H M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

structure Examination (hr : ∀ n, (v n).p.Origin W φ L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (pay : Payments (supply P) (length v)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along F X (fun _ _ => ∅) ρ ω h → pay.Paid ρ ω → Focus hr ρ ω →
    ∀ g, Plates W (v ∘ ρ) ω g →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (u : EuclideanRealL2), ‖u‖ = 1 →
    Tendsto (fun n => (Alarm.windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 u) →
    x.Inspected 0 u h g
  tests : ∀ ρ ω h, Along F X (fun _ _ => ∅) ρ ω h → pay.Paid ρ ω → Focus hr ρ ω →
    ∀ g, Plates W (v ∘ ρ) ω g →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.InspectedHistory h e J g

theorem Examination.inspected {hr : ∀ n, (v n).p.Origin W φ L B}
    {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
    {pay : Payments (supply P) (length v)}
    (b : Examination hr F X pay J) (M H : ℝ) (hl : Tendsto (length v) atTop atTop) :
    ∃ a : Faults v M, (∀ k, Cheap (supply P) (length v) H (a.bad k)) ∧
      Inspected hr F X a.bad J := by
  obtain ⟨a,hc,h⟩ := pay.faults M H hl
  have he {ρ ω y} (ht : Along F X a.bad ρ ω y) : Along F X (fun _ _ => ∅) ρ ω y :=
    ⟨ht.mono,ht.size,ht.limit,fun _ => Eventually.of_forall fun _ => by simp⟩
  exact ⟨a,hc,fun ρ ω y ht => b.probes ρ ω y (he ht) (h ρ ω ht.avoid),
    fun ρ ω y ht => b.tests ρ ω y (he ht) (h ρ ω ht.avoid)⟩

structure Orientation where
  α : ℕ → ℝ
  pos : ∀ n, 0 < α n
  limit : ∃ t > 0, Tendsto α atTop (𝓝 t)
  f : ℕ → Endpoint
  g : ℕ → Endpoint

def Orientation.X (a : Orientation) (step : ∀ n, (v n).Retained)
    (n : ℕ) (ω : Space Ω) (j : ℕ) :=
  let T := torusTranslationIsometry (v n).site.z
  let V (h : Endpoint) := (v n).vector (mul_pos (a.pos n) (v n).positive)
    (h.window (v n).radius_pos n)
  (step n).centered (T (V (a.f j))) (T (V (a.g j))) ω

structure MomentTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (pay : Payments (supply P) (length v)),
      Examination (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) pay J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ (a : Orientation) (pay : Payments (supply P) (length v)),
          Examination (fun n => origin _ (v n).allowed)
            (fun j => Endpoint.target (a.f j) (a.g j)) (a.X step) pay J

theorem MomentTests.plateTests (a : MomentTests W φ m L B scope J) (H : ℝ) :
    PlateTests W φ m L B scope J H := by
  refine ⟨a.origin,a.family,?_,?_⟩
  · intro v M hl hm hp hs ht
    obtain ⟨r,f,g,b,he⟩ := a.initial v M hl hm hp hs ht
    exact ⟨r,f,g,he.inspected M H hl⟩
  · intro v M hl hm hp hs ht step
    obtain ⟨r,e,b,he⟩ := a.later v M hl hm hp hs ht step
    obtain ⟨c,hc,ho⟩ := he.inspected M H hl
    exact ⟨r,⟨c,e.α,e.pos,e.limit,e.f,e.g⟩,hc,ho⟩

theorem MomentTests.tests (a : MomentTests W φ m L B scope J) (H : ℝ) :
    Tests W φ m L B scope J H := (a.plateTests H).tests

end Critical.Shield.Alarm.OffBall

