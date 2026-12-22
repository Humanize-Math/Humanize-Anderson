import Critical.ShortLocalPaired
import Critical.ShortProbeReduce

/-! The two recorded radii share the same sufficiently large order
and the same deterministic bound on every sample. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm ShortAt Alarm.Mass Trajectory.FirstContact Topology


open HeatVectors Locality

def PairedChecks (K ρ : ℝ) (z : Record.Box) {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) : Prop :=
  ∀ k l, k ≤ l → ∀ (hk : r.Holds w k) (hl : r.Holds ((scale j)^(1/50:ℝ)*w) l),
    Nonempty ((m.shortObservation W φ d q p h hv ha r hp hw hk).PairedTests
      (m.shortObservation W φ d q p h hv ha r hp
        (mul_pos (Real.rpow_pos_of_pos (scale_pos j) _) hw) hl) hw h₁ z K ρ)



private def oneSample {Z : Type} [MeasurableSpace Z] {δ : ℝ} (y : Contact Z δ) (x : Z) :
    Contact Unit δ where
  s := y.s
  b := ⟨y.b.ref,fun _ => y.b.V x,fun _ => measurable_const,fun _ => y.b.symm x⟩
  a := y.a
  principal := y.principal
  pos := y.pos
  gap _ := y.gap x

private theorem fixed_inverse {Z : Type} [MeasurableSpace Z] {δ : ℝ}
    (y : Contact Z δ) (x : Z) : y.G x = (oneSample y x).G () :=
  (y.inverse x).unique ((oneSample y x).inverse ())

variable {W φ d q m}

theorem paired_bounds (hd : d.s.β ≤ 10*q.δ) :
    ∃ K₀ c₀ : ℝ, 0 < c₀ ∧ ∀ K > 0, K₀ ≤ K → ∀ᶠ j in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)
      (z : Record.Box), reference p = a z →
      ∀ {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1), stretch (scale j)*w ≤ 1 →
      2*Real.pi*(stretch (scale j)*w) ≤ 1 →
      ∀ {K' ρ C : ℝ}, K' ≤ K → C ≤ c₀ →
      m.PairedChecks W φ d q p h hv ha r hp K' ρ z hw h₁ →
      m.CoreChecks W φ d q p h hv ha r hp K ρ C z hw h₁ := by
  have hh : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨K₀,c₀,hc₀,he⟩ := Probe.lift_estimate Unit q.beta hh
  obtain ⟨D,κ,hκ,hR⟩ := Locality.ranges q.beta hh
  refine ⟨K₀,min c₀ 1,lt_min hc₀ zero_lt_one,?_⟩
  intro K hK hk
  filter_upwards [scale_tendsto.eventually (eventually_paid κ D q.beta hK)] with j hN
  intro Ω _ P W φ m L B p h hv ha r hp z hz w hw h₁ hu hπ K' ρ C hk' hc h₀ k l hkl hi hj
  obtain ⟨e⟩ := h₀ k l hkl hi hj
  apply e.core hk'
  intro ω
  let M := stretch (scale j)
  have hm := stretch_lb hN.positive
  have hM : 0 < M*w := mul_pos (zero_lt_one.trans_le hm) hw
  have hw' : w ≤ M*w := le_mul_of_one_le_left hw.le hm
  let y := m.shortObservation W φ d q p h hv ha r hp hw hi
  let y' := m.shortObservation W φ d q p h hv ha r hp hM hj
  obtain ⟨u,x,hu',hs,hp',hg⟩ := short_inverse_tape W φ d q m p h hv ha r hp hd hw hi z hz ω
  obtain ⟨v,x',hv',hs',hp'',hg'⟩ := short_inverse_tape W φ d q m p h hv ha r hp hd hM hj z hz ω
  have r₀ := hR hM hu hπ
  let l₀ := Decay.radial 0 (M*w) κ
  have hW : Pair l₀ (ShortLift.R w (y.G ω)) (2/d.s.β) := by
    rw [show y.G ω = u.G x from hg]
    simpa only [one_mul,one_pow,mul_one] using r₀.potential z hw (le_refl 1)
      (by rw [one_mul]; exact hw') u x hu' (by rwa [one_mul]) (by rwa [one_mul])
  have hY : Pair l₀ (y'.upper ω) (2/d.s.β*M^2) := by
    change Pair l₀ (ShortLift.R w (y'.G ω)) _
    rw [show y'.G ω = v.G x' from hg']
    exact r₀.potential z hw hm le_rfl v x' hv' hs' hp''
  obtain ⟨h₁',h₂⟩ := rows y y' hw h₁ z ω hz hu hκ (hc.trans (min_le_right _ _)) hN r₀ hW hY
  refine ⟨h₁',h₂,?_⟩
  change (2*Real.sqrt traceC+1)*WeightedSize w C (y.lift hw h₁ z ω) ≤ K
  rw [y.lift_eq hw h₁ z hz,show y.G ω = u.G x from hg,fixed_inverse u x]
  exact he hw h₁ ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans hπ)
    z (oneSample u x) () hu' hs hp' hk (hc.trans (min_le_left _ _))

end Critical.Shield.Method
