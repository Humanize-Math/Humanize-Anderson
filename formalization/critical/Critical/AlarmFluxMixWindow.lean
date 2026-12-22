import Critical.AlarmFluxMixRead
import Critical.AlarmColumnNearSeed

/-! Uniform spatial mixing for the two polarized columns at every
record time. The separation parameter is chosen after the exponent. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


structure PairWindow
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) where
  K : ℝ
  E : ℝ
  rate : ℝ
  N : ℝ
  low : 1 ≤ K
  bound : 0 ≤ E
  pos : 0 < rate
  mix : ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
    v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j ≤ v.j →
    ∀ {x : ℝ}, x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
    ∀ {D α : ℝ}, 128*Real.pi ≤ D → α ≤ rate →
    Real.exp x + m.padding φ v.p.i v.p.r j ≤ D*Real.exp x/12 →
    ∀ {c : ℝ}, |c| ≤ 1 →
    ColumnMix (supply P) (evaluation (supply P) (pairedField v j x c) x)
      (K/Real.exp x^2) (E/Real.exp x^2) D α (Real.exp x)

theorem pair_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) : Nonempty (PairWindow W φ m L B) := by
  obtain ⟨H,b,N,hH,hb,hp⟩ := paired_tape W φ m h L B
  obtain ⟨C,d⟩ := spatial_cost (half_pos hb)
  have hc := d.bound
  refine ⟨⟨max 1 (2*H*C),2*H*C,b/(256*Real.pi),N,le_max_left _ _,by positivity,by positivity,?_⟩⟩
  intro s v ho hn j hj x hx D α hd ha hpad c hc
  obtain ⟨hh,hz,hr⟩ := twist_stationary ho hmv hj hx c
  exact read_column_tape (v := v) hh hz hr hd hH (le_max_right _ _) d ha
    (hj.trans_lt v.inside) hpad (hp ho hn hj hx hc)

theorem fourth_first {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {V : Z → UnitTorusOperator} {A M : ℝ} (h : StartFourth ν V x A M) (p : UnitTorus) :
    A*(∫ z, ‖evaluation ν V x z p‖ ∂ν) ≤ nearSeed M := by
  have ha := h.positive
  have hb := h.joint p p p (fun z => (‖evaluation ν V x z p‖ : ℂ)) 1 (by
    intro z
    rw [pow_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    have he : 1 ≤ 1+A*‖evaluation ν V x z p‖ := le_add_of_nonneg_right (by positivity)
    exact (le_mul_of_one_le_right (by positivity) he).trans (le_mul_of_one_le_right (by positivity) he))
  rw [pow_one,integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ => norm_nonneg _))] at hb
  exact hb

theorem initial_difference {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {V U : Z → UnitTorusOperator} {n M : ℝ} (_hn : 0 < n)
    (h : SymField V) (g : SymField U)
    (hf : StartFourth ν V x (Real.sqrt n*Real.exp x^2) M)
    (p : UnitTorus) :
    (∫ z, ‖evaluation ν (twist V U x 1) x z p - evaluation ν (twist V U x (-1)) x z p‖ ∂ν) ≤
      (2*nearSeed M/Real.sqrt n)/Real.exp x^2 := by
  have h₀ (u : ℂ) : ‖(1:ℝ) • u - (-1:ℝ) • u‖ = 2 * ‖u‖ := by
    rw [neg_smul,one_smul,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg zero_le_two]
  simp_rw [twist_eval ν h g,add_sub_add_right_eq_sub,h₀]
  rw [integral_const_mul]
  have he := (le_div_iff₀' hf.positive).mpr (fourth_first hf p)
  exact (mul_le_mul_of_nonneg_left he zero_le_two).trans_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

