import Critical.AlarmOffPrice
import Critical.AlarmTestingJoint

/-! Selection at any prescribed cost H, with a possibly sharper event
cost p. The parameter M in the variance is independent of both. The
auxiliary ticket is used solely to price the exceptional events. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout OffBall Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {X : ℕ → Space Ω → ℕ → ℝ} {E : ℕ → Set (Space Ω)}
  {F : ℕ → EuclideanRealL2} {H M p : ℝ}

structure ProjectionRows (v : ℕ → Visit (law P : Measure (Space Ω)) scope)
    (F : ℕ → EuclideanRealL2) (X : ℕ → Space Ω → ℕ → ℝ) (M : ℝ) : Prop where
  integrable : ∀ (s : Finset ℕ) (u : s → ℚ) n θ,
    Integrable (fun ω => Real.exp ((θ * length v n) * ∑ i : s, (u i : ℝ) * X n ω i))
      (supply P)
  quadratic : ∀ (s : Finset ℕ) (u : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
    mgf (fun ω => ∑ i : s, (u i : ℝ) * X n ω i) (supply P) (θ*length v n) ≤
      Real.exp ((θ^2*(variance M*‖∑ i : s, (u i : ℝ) • F i‖^2)/2 + η)*length v n)

theorem Projections.rows
    (d : Projections (fun _ => supply P) (Alarm.length v) (margin v) M) :
    ProjectionRows v d.f d.X M :=
  ⟨d.integrable,d.quadratic⟩

def AtCost (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (p : ℝ)
    (E : ℕ → Set (Space Ω)) : Prop :=
  ∀ a > p, ∀ᶠ n in atTop, Real.exp (-a*length v n) ≤ (supply P).real (E n)

structure Sample (hr : ∀ n, (v n).p.Origin W φ L B)
    (F : ℕ → EuclideanRealL2) (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω))
    (E : ℕ → Set (Space Ω)) (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) (h : EuclideanRealL2) : Prop where
  mono : StrictMono ρ
  event : ∀ n, ω n ∈ E (ρ n)
  limit : ∀ i, Tendsto (fun n => X (ρ n) (ω n) i) atTop (𝓝 ⟪F i,h⟫_ℝ)
  avoid : ∀ j, ∀ᶠ n in atTop, ω n ∉ bad j (ρ n)
  focus : Focus hr ρ ω

theorem Sample.sub {hr : ∀ n, (v n).p.Origin W φ L B}
    {bad : ℕ → ℕ → Set (Space Ω)} {ρ : ℕ → ℕ} {ω : ℕ → Space Ω} {h : EuclideanRealL2}
    (d : Sample hr F X bad E ρ ω h) {t : ℕ → ℕ} (ht : StrictMono t) :
    Sample hr F X bad E (ρ ∘ t) (ω ∘ t) h := by
  refine ⟨d.mono.comp ht,fun n => d.event (t n),fun i => (d.limit i).comp ht.tendsto_atTop,
    fun j => ht.tendsto_atTop.eventually (d.avoid j),
    ht.tendsto_atTop.eventually d.focus.clean,?_⟩
  obtain ⟨K,hK,hs⟩ := d.focus.bounded
  exact ⟨K,hK,fun j => ht.tendsto_atTop.eventually (hs j)⟩

theorem ProjectionRows.select (hx : ProjectionRows v F X M)
    (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Reference v)
    (hf : m.Profiles) (hs : ∀ n, (v n).Trusted)
    (hl : Tendsto (length v) atTop atTop) (hm : 0 < M)
    (hp : 0 ≤ p) (hH : p ≤ H) (hc : Clipping W φ H B)
    (he : AtCost v p E) (x : Faults v (ticket H)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) (h : EuclideanRealL2),
      ‖h‖^2 ≤ 2*p*variance M ∧ Sample hr F X x.bad E ρ ω h := by
  obtain ⟨K,hK,y,hy⟩ := few W φ hf hl hr hs (ticket H)
  obtain ⟨c,hc₀,hc₁⟩ := hc.cheap hl ha hr
  let z := y.adjoin (fun n => changed φ (Seed.copy W 0) B (v n).p.i)
    ((ticket_eq H).trans_lt hc₀) (by
      filter_upwards [hc₁] with n hn
      rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hn)
  obtain ⟨d,hd⟩ := combined x z
  have hE (a : ℝ) (ha : p < a) : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a*length v n)) ≤ supply P (E n) := by
    filter_upwards [he a ha] with n hn
    rw [← ofReal_measureReal (μ := supply P) (s := E n) (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hn
  have hv : 0 ≤ variance M := by unfold variance; positivity
  obtain ⟨ρ,ω,h,hρ,hω,hh,hx',hb⟩ := rareHilbertProfile_of_rational_family_mgf_and_exclusions
    (fun _ => supply P) (length v) hl hp hv E X F hE hx.integrable hx.quadratic d.bad
    (fun k => by
      obtain ⟨a,ha,hh⟩ := d.negligible k
      exact ⟨a,hH.trans_lt ((ticket_eq H).symm.trans_lt ha),hh⟩)
  obtain ⟨h₁,h₂⟩ := hd ρ ω hb
  refine ⟨ρ,ω,h,(Real.le_sqrt (norm_nonneg _) (by positivity)).mp hh,
    hρ,hω,hx',h₁,h₂ 0,K,hK,?_⟩
  intro t
  have h₃ : ∀ᶠ n in atTop, ω n ∉ y.bad t (ρ n) := h₂ (t+1)
  filter_upwards [h₃] with n hn
  rw [hy] at hn
  exact fun j hj => le_of_not_gt fun hu => hn ⟨j,hj,hu⟩

end Critical.Shield.Alarm