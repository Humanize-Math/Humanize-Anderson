import Critical.PairPrefixVelocities

/-! The covariance jump only needs an order-one slot bound on the
incoming field. A deterministic heat estimate suffices. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPostIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan

def decision (v : Visit (law P : Measure (Space Ω)) scope) :=
  (full v).logRadius (v.j+1)

theorem at_decision (v : Visit (law P : Measure (Space Ω)) scope) :
    decision v ∈ Icc ((full v).logRadius v.j) ((full v).logRadius (v.j+1)) :=
  right_mem_Icc.mpr ((full v).ordered _ (le_refl v.j))

theorem decision_time (v : Visit (law P : Measure (Space Ω)) scope) :
    radiusTime (decision v) = v.p.r.t (v.j+1) := (full v).time _

theorem decision_radius (v : Visit (law P : Measure (Space Ω)) scope) :
    Real.exp (decision v) = crossRadius v.p.r v.j := by
  rw [decision,Track.logRadius,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]

def incoming (v : Visit (law P : Measure (Space Ω)) scope) :=
  (full v).field v.j (decision v)

theorem incoming_slots (q : Seed.Plan β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope},
      v.p.Origin W φ L B → v.p.i.length = n →
      Force.SlotBound (supply P) (incoming v) (decision v) 2 C ∧
        2*Real.pi*crossRadius v.p.r v.j ≤ 1 := by
  obtain ⟨C,c,hC,hc,h⟩ := Scan.kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨max C 1,le_max_right _ _,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop (2*Real.pi))] with n hn
  intro Ω _ P W φ m L B scope v ho he
  subst n
  let x := decision v
  obtain ⟨hu,hπ⟩ := (full v).small_radii ho hn (le_refl v.j) (at_decision v)
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos _).le hu (n := 2)]
  have he := h (full v) ho (le_refl v.j) (at_decision v) hu hπ (Force.peeling x)
    (by unfold x radiusTime; ring) ht
  refine ⟨⟨le_max_of_le_left hC,Force.slot_meas
    ((full v).measurable_field ho.regular (le_refl v.j) (at_decision v)) _,?_⟩,?_⟩
  · rintro ⟨u,t⟩
    have hu' (z) : ‖Force.windowSlot (incoming v) x (u,t) z‖ ≤ max C 1/(Real.exp x)^6 := by
      rw [le_div_iff₀' (by positivity)]
      exact (he z u t).trans ((mul_le_of_le_one_right hC
        (edge_le_one hc (Real.exp_pos x) _ _)).trans (le_max_left _ _))
    simpa only [measure_univ,ENNReal.one_rpow,one_mul] using
      (eLpNorm_le_of_ae_bound (p := ((2:ℕ):ℝ≥0∞)) (μ := supply P) (.of_forall hu'))
  · rw [← decision_radius]
    exact hπ

end Critical.Shield.Alarm.OffBall.Source
