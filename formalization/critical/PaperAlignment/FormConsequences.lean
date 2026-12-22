import PaperAlignment.FormSelection
import PaperAlignment.FormSelected

/-! From the exponential event price and the estimates on the
countable test family all the way to the order of the weak inverse.
The comparison margin is set by the event cost, not by the price
chosen to control exceptional events. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout OffBall Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {X : ℕ → Space Ω → ℕ → ℝ} {E : ℕ → Set (Space Ω)}
  {F : ℕ → EuclideanRealL2} {H M p : ℝ}
  {J κ : ℝ} {hr : ∀ n, (v n).p.Origin W φ L B}
  {h : EuclideanRealL2} {b : Schedule v} {d : Marks v (ticket H) J}

theorem ProfileSelection.formdom (a : ProfileSelection hr b d X E h) (ha : Reference v)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hh : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq)
    (i : ℕ) : a.operators.x.WeakDom a.sparse h κ i :=
  Series.formdom_of_weighted (fun n => hr (a.ρ n))
    (b.timing.steps.comp a.mono.tendsto_atTop)
    (ha.matrices.sub a.mono) a.sparse b.pos b.small a.weighted a.matched hk hk' hh i

theorem Schedule.select_formdom (b : Schedule v) (d : Marks v (ticket H) J)
    (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Reference v)
    (hf : m.Profiles) (hs : ∀ n, (v n).Trusted)
    (hl : Tendsto (length v) atTop atTop) (hm : 0 < M)
    (hp : 0 ≤ p) (hH : p ≤ H) (hc : Clipping W φ H B) (he : AtCost v p E)
    (hx : ProjectionRows v b.target X M) (hu : Changes v (ticket H) b.a b.pos X)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hcost : 2*p*variance M ≤ (1-κ)^2*sobolevSq) :
    ∃ (h : EuclideanRealL2) (a : ProfileSelection hr b d X E h),
      ‖h‖^2 ≤ 2*p*variance M ∧ ∀ i, a.operators.x.WeakDom a.sparse h κ i := by
  obtain ⟨h,hh,⟨a⟩⟩ := b.select d hr ha hf hs hl hm hp hH hc he hx hu
  have hk₀ := sub_nonneg.mpr hk'
  have hb : ‖h‖ ≤ (1-κ)*Real.sqrt sobolevSq := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk₀] using Real.sqrt_le_sqrt (hh.trans hcost)
  exact ⟨h,a,hh,a.formdom ha hk hk' hb⟩

theorem Schedule.select_conditional_formdom (b : Schedule v) (d : Marks v (ticket H) J)
    (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Reference v)
    (hf : m.Profiles) (hs : ∀ n, (v n).Trusted)
    {A : ℕ → Set (Space Ω)} {γ : ℕ → ℝ}
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (he : Occupied (supply P) (length v) γ H A E)
    (hx : Exterior (supply P) (length v) H A X)
    (hu : Changes v (ticket H) b.a b.pos X) :
    ∃ a : ProfileSelection hr b d X E 0, ∀ i, a.operators.x.WeakDom a.sparse 0 1 i := by
  obtain ⟨a⟩ := b.select_conditional d hr ha hf hs hH hc he hx hu
  exact ⟨a,a.formdom ha zero_lt_one le_rfl (by simp)⟩

end Critical.Shield.Alarm

#print axioms Critical.Shield.Alarm.Schedule.select_formdom
#print axioms Critical.Shield.Alarm.Schedule.select_conditional_formdom
