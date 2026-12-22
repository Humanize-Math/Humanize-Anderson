import Critical.AlarmEndSlots
import Critical.JointOffVelocity

/-! Restore the first noise coordinate before taking the cumulant.
Each order is controlled with the same exponential rate. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 890000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m} {n j : ℕ} {x H γ A : ℝ}

theorem spread_tape {V : Space Ω → UnitTorusOperator}
    (h : OffBall.Source.HasTape W φ m p j (Real.exp x) H γ
      (OffBall.Source.raw (peeling x) ∘ V))
    (hr : ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 32*Real.pi ≤ A)
    (hp : m.padding φ p.i p.r j ≤ A*Real.exp x)
    (hh : 0 ≤ H) (hg : 0 < γ) (hn : n ≤ 4) :
    Spread (pace γ) (Real.exp x) (tally A H γ n)
      (tensor (I := Fin n) (law P : Measure (Space Ω)) V x) := by
  obtain ⟨F,hF,hL,he⟩ := h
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
  have hu := spread_samples ht hs hF hL (Real.exp_pos _) hh hg ha hn
  intro z i k
  have hz := (sample_slots hF hL (Real.exp_pos _) hh hg ha z).meas
  have e := hu z i k
  dsimp only at e
  rw [uvOrderedCumulant_comp_measurePreserving ht' _ hz,
    ← uvOrderedCumulant_comp_measurePreserving hd' _ hz] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg norm
  unfold tensor physicalHeatCumulant
  apply congrArg (uvOrderedCumulant _)
  funext l u
  change _ = (F (D u) (z (l,false),z (l,true)) : ℂ)
  have hf : OffBall.Source.raw (peeling x) (V u) = F (D u) := congrFun he u
  rw [← hf]
  exact (physicalHeatSmoothedKernel_real_of_conjugation (peeling x) (V u) (hr u) _ _).symm

theorem pad_tape (h : p.Origin W φ L B) (hj : j < p.r.k) (hx : p.r.t j ≤ (Real.exp x)^2) :
    m.padding φ p.i p.r j ≤ 2*m.separation φ L B * Real.exp x := by
  obtain ⟨_,i,_,_,_,_,_,r,_,start,_,_,_,rfl⟩ := h
  exact OffBall.margin_bound m i r start.hl start.hb hj (Real.exp_pos x) hx

theorem spreads (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ A H γ N₀ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), ∀ n ≤ 4,
      Spread (pace γ) (Real.exp x) (tally A H γ n)
        (tensor (I := Fin n) (law P : Measure (Space Ω)) (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := OffBall.Source.tape_sources (L := L) (B := B) W φ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation φ L B)
  refine ⟨A,H,γ,N₀,hH,hγ,?_⟩
  intro s v ho hlen r j hj x hx n hn
  obtain ⟨h₁,h₂⟩ := OffBall.Source.interval m r hj hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (v.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (OffBall.Source.field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ hn

end Critical.Shield.Alarm.Mass.Force
