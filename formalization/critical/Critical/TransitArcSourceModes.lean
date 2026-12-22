import Critical.ClockProfileDirectional
import Critical.TransitArcSourceFinite

/-! Uniform control of the nonconstant projected means using only the preceding low orders. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}


theorem PeelControl.low_modes (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ c in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      c^16 ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        ∀ k, Tangent.Cubic.Feed.Low k → |M r j 0 t - M r j k t| ≤ 1/c^12 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((h.slot_windows (scope := scope)).and (hp.and (h 1 one_pos)))
  letI : Fintype {k : Grid 4 // Tangent.Cubic.Feed.Low k} :=
    Tangent.Cubic.Feed.finite_low.fintype
  have hw₀ := eventually_all.mpr (fun k : {k : Grid 4 // Tangent.Cubic.Feed.Low k} =>
    mode_estimate k.1 hC hκ)
  filter_upwards [eventually_ge_atTop Q,hw₀,eventually_ge_atTop (1:ℝ)] with c hc hw hc'
  intro b hl ha r j hj t ht k hk
  obtain ⟨hs,hp,hn⟩ := hQ b.p.i.length (hc.trans
    ((le_self_pow₀ hc' (by decide : (16:ℕ) ≠ 0)).trans hl))
  have ho := ha.1.origin
  have h₀ := (hp r ho rfl (hs b rfl ha r)).kernel j hj t ht
  have hr := hj.trans r.prior
  have hu := (OffBall.Source.interval m r hj ht).2.trans
    (b.p.r.unit _ (hr.trans_lt b.inside))
  have h₁ := scan_arc hr (retained_arc r hj ht)
  have h₂ := ha.2.2
  have hm := (hn b.p rfl ha.1 j (hr.trans b.inside.le) t h₁
    ⟨fun i hi => h₂ i (by omega),fun y hy _ => h₂ j (by omega) y hy,
      (h₂ j (by omega) t h₁).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => ha.2.1 i (hi.trans_le hr))).1.first
  rw [retained_field ho r hj ht] at hm
  obtain ⟨U,hU⟩ := (r.inputs ho hj ht).field.bound
  have ht' : Limited (fun _ : Fin 1 => r.field j t) :=
    ⟨fun _ => (r.inputs ho hj ht).measurable,|U|,abs_nonneg _,
      fun _ z => (hU z).trans (le_abs_self U)⟩
  have hg : 0 ≤ coupling b.p.i.strength b.p.i.ε :=
    (div_pos b.p.i.coupling_pos (Real.sqrt_pos.mpr b.p.i.length_pos)).le
  exact (directional_mode ho hj ht _).trans
    (hw ⟨k,hk⟩ hu hg (low_magnitude ha hc' hl) (ht'.cont μ₀ (peeling t)) h₀ hm)

end Critical.Shield.Method
