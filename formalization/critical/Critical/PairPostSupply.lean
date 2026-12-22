import Critical.PairPostMedium

/-! Identification of the local outgoing tape with the sample used for
the incoming arc. Both readings depend on the very same noise. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPostSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

theorem post_supply (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ H γ : ℝ, 0 ≤ H ∧ 0 < γ ∧ ∀ᶠ l in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = l → ∀ j < a.r.k,
      ∀ {x : ℝ}, radiusTime x = a.r.t (j+1) →
      Nonempty (Post a j x) ∧ HasTape W φ m a j (Real.exp x) H γ
        (raw (Force.peeling x) ∘ courseField a (j+1) x) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := Collar.post_snapshots_local m hm (by norm_num : (0:ℝ) < 1/16) (1/16)
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,γ,hH,hγ,?_⟩
  filter_upwards [eventually_ge_atTop (2*D)] with l hl
  intro a ho he j hj x hx
  have hn := ho.high
  have hv := ho
  obtain ⟨N,i,c,ξ,G,hG,hn',r,_,start,hd',hc,_,rfl⟩ := ho
  change i.length = l at he
  change i.length ≤ 2*N at hn
  change j < r.k at hj
  change radiusTime x = r.t (j+1) at hx
  have ht : 4*(radiusTime x/16) ≤ 1 := by rw [hx]; linarith only [r.unit _ hj]
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  obtain ⟨p,hp,hprep,hF,hdec⟩ := hD N (by linarith only [hn,hl,he]) i r hG hn' start.low
    start.hl start.hb hc hd' j hj (Real.exp_pos x) hx (Force.peeling x) h₀.le h₀.ge ht
  let d := matrixKinetic G hG
  let A := matrixHeat G hG
  let b := physical W φ m L B N i c ξ hG hn' r
  let T := m.data W φ i r j
  have ref (k : ℕ) : (b.pre k).ref = d :=
    (m.rule W r A ⌊i.length⌋₊).principal r hn' (sample φ (Seed.copy W 0) B i c d) k
  have eq (z : Space Ω) : (p (T z)).U = (b.pre (j+1)).V z := by
    rw [hp]
    exact m.same_potential W φ i r B c d A hn' j z j le_rfl (fun _ => true)
  let k : Post b j x := ⟨fun z => p (T z),(ref _).trans (ref 0).symm,eq,fun z => hprep (T z)⟩
  refine ⟨⟨k⟩,_,hF,hdec,?_⟩
  funext z
  exact congrArg (raw (Force.peeling x)) (k.field hv z)

theorem outgoing_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ᶠ l in atTop, ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → a.i.length = l → ∀ j < a.r.k,
      ∀ {x : ℝ}, radiusTime x = a.r.t (j+1) →
      Nonempty (Post a j x) ∧
        Force.Spread γ (Real.exp x) K (Force.tensor (I := Fin 2) (supply P) (courseField a (j+1) x) x) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := post_supply W φ m L B hm
  let A := max (32*Real.pi) (2*m.separation φ L B)
  refine ⟨Force.tally A H γ 2,Force.pace γ,Force.tally_nonneg hH _ _ _,Force.pace_pos hγ,?_⟩
  filter_upwards [hh] with l hl
  intro a ho he j hj x hx
  obtain ⟨⟨p⟩,hp⟩ := hl ho he j hj hx
  have hu : a.r.t j ≤ (Real.exp x)^2 := (a.r.step _ hj).1.trans_eq hx.symm
  have ht := (Force.pad_tape ho hj hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  exact ⟨⟨p⟩,Force.spread_tape hp (p.real ho) hj (le_max_left _ _) ht hH hγ (by decide)⟩

end Critical.Shield.Alarm.OffBall.Source
