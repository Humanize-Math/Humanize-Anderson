import Critical.AlarmEndTape

/-! Independent components on a restored noise tape for a finite
array of different slots. All entries use the same padding radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleSpliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {n j : ℕ} {x w H γ A : ℝ}

theorem spread_array {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {T : Z → Tape j} (ht : Measurable T) (hs : SpatialSplit μ T (A*w))
    {F : Fin n → Tape j → OffBall.Test}
    (hf : ∀ i, Measurable (OffBall.Source.joint (F i)))
    (h : ∀ i, OffBall.Source.Local (F i) w H γ) (hw : 0 < w) (hh : 0 ≤ H) (hg : 0 < γ)
    (ha : 32*Real.pi ≤ A) (hn : n ≤ 4) :
    Spread (n := n) (pace γ) w (tally A H γ n)
      (fun z => uvOrderedCumulant μ (fun i => samples (F i) z i ∘ T)) := by
  rintro z ⟨i,u⟩ ⟨k,v⟩
  have hu : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hslt : Method.Cluster.Slots (fun i => samples (F i) z i)
      (fun i => z (i,false)) (fun i => z (i,true)) w (A*w) (2*H/w^6) (γ/(32*Real.pi)) :=
    ⟨fun i => (sample_slots (hf i) (h i) hw hh hg ha z).meas i,
     fun i => (sample_slots (hf i) (h i) hw hh hg ha z).size i,
     fun {_} hR i => (sample_slots (hf i) (h i) hw hh hg ha z).near hR i⟩
  have e := hslt.every hw (by positivity)
    (by positivity) hu hs ht i k (!u) (!v)
  dsimp only at e
  rw [show (if (!u) = true then z (i,false) else z (i,true)) = z (i,u) by cases u <;> rfl,
      show (if (!v) = true then z (k,false) else z (k,true)) = z (k,v) by cases v <;> rfl,
      Fintype.card_fin,div_pow,← pow_mul,← mul_div_assoc] at e
  refine e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (by positivity))))
      (div_nonneg (tally_nonneg hh A γ n) (by positivity)))
  have ht' : Method.Cluster.Slots.span (Fin n) ≤ 44 := by
    rw [Method.Cluster.Slots.span,Fintype.card_fin]
    have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (Method.Cluster.Slots.span_pos _) ht'

theorem spread_tape_array {V : Fin n → Space Ω → UnitTorusOperator}
    (h : ∀ i, OffBall.Source.HasTape W φ m p j (Real.exp x) H γ
      (OffBall.Source.raw (peeling x) ∘ V i))
    (hr : ∀ i z f, unitTorusL2Conjugation (V i z f) = V i z (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 32*Real.pi ≤ A)
    (hp : m.padding φ p.i p.r j ≤ A*Real.exp x)
    (hh : 0 ≤ H) (hg : 0 < γ) (hn : n ≤ 4) :
    Spread (pace γ) (Real.exp x) (tally A H γ n)
      (physicalHeatCumulant (law P : Measure (Space Ω)) (peeling x) V) := by
  choose F hF hL he using h
  let T := m.restoredTape W φ p.i p.r j
  let D := m.data W φ p.i p.r j
  let ν := (Seed.product P : Measure (ℕ → Ω))
  have hs : SpatialSplit ν T (A*Real.exp x) :=
    fun l a _ hR hD => m.spatial_split W φ p.i p.r j hj l a hR (hp.trans hD)
  have ht : Measurable T := m.restoredTape_meas W φ p.i p.r j
  have hd : Measurable D := m.data_measurable W φ p.i p.r j
  have ht' : MeasurePreserving T ν ((supply P).map D) :=
    ⟨ht,m.restore_law W φ p.i p.r j⟩
  have hd' : MeasurePreserving D (supply P) ((supply P).map D) := ⟨hd,rfl⟩
  have hu := spread_array ht hs hF hL (Real.exp_pos _) hh hg ha hn
  intro z i k
  have hz (i) := (sample_slots (hF i) (hL i) (Real.exp_pos _) hh hg ha z).meas i
  have e := hu z i k
  dsimp only at e
  rw [uvOrderedCumulant_comp_measurePreserving ht' (fun i => samples (F i) z i) hz,
    ← uvOrderedCumulant_comp_measurePreserving hd' (fun i => samples (F i) z i) hz] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg norm
  unfold physicalHeatCumulant
  apply congrArg (uvOrderedCumulant _)
  funext l u
  change _ = (F l (D u) (z (l,false),z (l,true)) : ℂ)
  have hf : OffBall.Source.raw (peeling x) (V l u) = F l (D u) := congrFun (he l) u
  rw [← hf]
  exact (physicalHeatSmoothedKernel_real_of_conjugation (peeling x) (V l u) (hr l u) _ _).symm

end Critical.Shield.Alarm.Mass.Force
