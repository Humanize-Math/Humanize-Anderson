import PaperAlignment.ShapeMasksRegion

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance masksVaryFocus : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Method.PointCut.Look (OnSegment)


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {M J : ℝ}

def Faults.vary_clip (d : Faults b M) (hr : ∀ n, Regular (b n).p) (hm : Tendsto (margin b) atTop (𝓝 M))
    (L B : ℕ → ℝ) (h : ∀ n, Start (χ n) (Seed.copy W 0) q.setup (L n) (B n) (b n).p.N (b n).p.i) :
    Faults b M := d.adjoin (fun n => changed (χ n) (Seed.copy W 0) (B n) (b n).p.i)
      (ceiling hr hm) (.of_forall fun n => by
        rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω)))
          (s := changed (χ n) (Seed.copy W 0) (B n) (b n).p.i)
          (measure_ne_top _ _)]
        have he : length b n ≤ 2*(b n).p.N := (h n).high
        have hp : 0 < length b n := (b n).p.i.length_pos
        exact ENNReal.ofReal_le_ofReal ((h n).price.trans (Real.exp_le_exp.mpr
          (by linarith only [he,hp]))))

structure VaryFocus (hr : ∀ n, (b n).p.Origin W (χ n) L B)
    (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) : Prop where
  clean : ∀ᶠ n in atTop, ω n ∉ changed (χ (ρ n)) (Seed.copy W 0) B (b (ρ n)).p.i
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, ∀ᶠ n in atTop, ∀ j < (b (ρ n)).j,
    (((b (ρ n)).lit W (hr (ρ n)).regular d j (ω n)).card:ℝ) ≤ K

theorem vary_focused (hχ : OnSegment χ φ ψ) (hr : ∀ n, (b n).p.Origin W (χ n) L B) (hp : m.Profiles)
    (hl : Tendsto (length b) atTop atTop) (hm : Tendsto (margin b) atTop (𝓝 M))
    (hs : ∀ n, (b n).Trusted) (x : Faults b M) :
    ∃ d : Faults b M, ∀ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω),
      (∀ j, ∀ᶠ n in atTop, ω n ∉ d.bad j (ρ n)) →
      (∀ j, ∀ᶠ n in atTop, ω n ∉ x.bad j (ρ n)) ∧ VaryFocus hr ρ ω := by
  obtain ⟨K,hK,y,h⟩ := vary_few W φ ψ hχ hp hl hr hs M
  let z := Faults.vary_clip y (fun n => (hr n).regular) hm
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

structure VaryCompactTests (hr : ∀ n, (b n).p.Origin W (χ n) L B) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ p : ∀ n, High (observe (observations b) ρ ω n) (m.H-3),
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (ProbeEquation (H := m.H-3)
      (b := observe (observations b) ρ ω ∘ η) h (fun n => p (η n)) (10*q.setup.δ))
  tests : ∀ ρ ω h, Along f X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ p : ∀ n, Ray (observe (observations b) ρ ω n) (4/3*(10*q.setup.δ)),
    (∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) →
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (Repair (δ := 10*q.setup.δ)
      (b := observe (observations b) ρ ω ∘ η) h (fun n => p (η n)) J)


theorem VaryCompactTests.equations (hχ : OnSegment χ φ ψ) {hr : ∀ n, (b n).p.Origin W (χ n) L B}
    {f : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ} {x : Faults b M}
    (h : VaryCompactTests hr f X x.bad J) (hp : m.Profiles) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hs : ∀ n, (b n).Trusted) :
    ∃ d : Faults b M, Equations b f X d.bad J := by
  obtain ⟨d,hd⟩ := vary_focused hχ hr hp hl hm hs x
  have he (ρ ω z) (hz : Along f X d.bad ρ ω z) : Along f X x.bad ρ ω z ∧ VaryFocus hr ρ ω :=
    ⟨⟨hz.mono,hz.size,hz.limit,(hd ρ ω hz.avoid).1⟩,(hd ρ ω hz.avoid).2⟩
  exact ⟨d,fun ρ ω z hz => h.probes ρ ω z (he _ _ _ hz).1 (he _ _ _ hz).2,
    fun ρ ω z hz => h.tests ρ ω z (he _ _ _ hz).1 (he _ _ _ hz).2⟩

end Critical.Shield.Alarm
