import Critical.AlarmFew
import Critical.AlarmRelaxedPath

/-! The selected realization agrees with the unclipped input and
has only finitely many active cells on the prior windows, uniformly
in the level. This support statement is a conclusion and is available
in both the initial and mesoscopic projection branches. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

section Combine
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {scope : Course Z m → Prop}
    {b : ℕ → Visit μ scope} {M : ℝ}

theorem combined (x y : Faults b M) :
    ∃ d : Faults b M, ∀ (ρ : ℕ → ℕ) (ω : ℕ → Z),
      (∀ j, ∀ᶠ n in atTop, ω n ∉ d.bad j (ρ n)) →
      (∀ j, ∀ᶠ n in atTop, ω n ∉ x.bad j (ρ n)) ∧
      (∀ j, ∀ᶠ n in atTop, ω n ∉ y.bad j (ρ n)) := by
  let f (p : ℕ × ℕ) := if p.1 = 0 then x.bad p.2 else y.bad p.2
  have hh (j : ℕ) : ∃ a > rate M, ∀ᶠ n in atTop,
      μ (f (Nat.unpair j) n) ≤ ENNReal.ofReal (Real.exp (-a*length b n)) := by
    unfold f
    split
    · exact x.negligible _
    · exact y.negligible _
  refine ⟨⟨fun j => f (Nat.unpair j),hh⟩,?_⟩
  intro ρ ω h
  change ∀ j, ∀ᶠ n in atTop, ω n ∉ f (Nat.unpair j) (ρ n) at h
  exact ⟨fun j => by simpa [f] using h (Nat.pair 0 j),
    fun j => by simpa [f] using h (Nat.pair 1 j)⟩

end Combine

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {M J : ℝ}

structure Focus (hr : ∀ n, (b n).p.Origin W φ L B)
    (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) : Prop where
  clean : ∀ᶠ n in atTop, ω n ∉ changed φ (Seed.copy W 0) B (b (ρ n)).p.i
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ᶠ n in atTop, ∀ j < (b (ρ n)).j,
    (((b (ρ n)).lit W (hr (ρ n)).regular d j (ω n)).card:ℝ) ≤ K

theorem focused (hr : ∀ n, (b n).p.Origin W φ L B) (hp : m.Profiles)
    (hl : Tendsto (length b) atTop atTop) (hm : Tendsto (margin b) atTop (𝓝 M))
    (hs : ∀ n, (b n).Trusted) (x : Faults b M) :
    ∃ d : Faults b M, ∀ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω),
      (∀ j, ∀ᶠ n in atTop, ω n ∉ d.bad j (ρ n)) →
      (∀ j, ∀ᶠ n in atTop, ω n ∉ x.bad j (ρ n)) ∧ Focus hr ρ ω := by
  obtain ⟨K,hK,y,h⟩ := few W φ hp hl hr hs M
  let z := Faults.clip W φ y (fun n => (hr n).regular) hm
    (fun _ => L) (fun _ => B) (fun n => (hr n).start)
  obtain ⟨d,hd⟩ := combined x z
  refine ⟨d,?_⟩
  intro ρ ω ha
  obtain ⟨hx,hz⟩ := hd ρ ω ha
  refine ⟨hx,hz 0,K,hK,?_⟩
  intro t
  have hv : ∀ᶠ n in atTop, ω n ∉ y.bad t (ρ n) := hz (t+1)
  filter_upwards [hv] with n hn
  rw [h] at hn
  exact fun j hj => le_of_not_gt fun hu => hn ⟨j,hj,hu⟩

structure CompactTests (hr : ∀ n, (b n).p.Origin W φ L B) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h → Focus hr ρ ω →
    ∀ p : ∀ n, High (observe (observations b) ρ ω n) (m.H-3),
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (ProbeEquation (H := m.H-3)
      (b := observe (observations b) ρ ω ∘ η) h (fun n => p (η n)) (10*q.setup.δ))
  tests : ∀ ρ ω h, Along f X bad ρ ω h → Focus hr ρ ω →
    ∀ p : ∀ n, Ray (observe (observations b) ρ ω n) (4/3*(10*q.setup.δ)),
    (∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) →
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (Repair (δ := 10*q.setup.δ)
      (b := observe (observations b) ρ ω ∘ η) h (fun n => p (η n)) J)


theorem CompactTests.equations {hr : ∀ n, (b n).p.Origin W φ L B}
    {f : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ} {x : Faults b M}
    (h : CompactTests hr f X x.bad J) (hp : m.Profiles) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hs : ∀ n, (b n).Trusted) :
    ∃ d : Faults b M, Equations b f X d.bad J := by
  obtain ⟨d,hd⟩ := focused hr hp hl hm hs x
  have he (ρ ω z) (hz : Along f X d.bad ρ ω z) : Along f X x.bad ρ ω z ∧ Focus hr ρ ω :=
    ⟨⟨hz.mono,hz.size,hz.limit,(hd ρ ω hz.avoid).1⟩,(hd ρ ω hz.avoid).2⟩
  exact ⟨d,fun ρ ω z hz => h.probes ρ ω z (he _ _ _ hz).1 (he _ _ _ hz).2,
    fun ρ ω z hz => h.tests ρ ω z (he _ _ _ hz).1 (he _ _ _ hz).2⟩

end Critical.Shield.Alarm

