import PaperAlignment.ShapeAlarmVisits

/-! From small points to window and slot bounds with common constants. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmJointOffTapeReadN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {H b w : ℝ} {j : ℕ}


theorem segment_tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W (segment φ ψ t₀ ht₀) m v.p j (Real.exp x) H b (raw ht ∘ r.field j x) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := interval m r hj hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    have hu := r.field_eq j x z
    rw [min_eq_left hj] at hu
    exact hu (e z)
  generalize hV : r.field j x = V at he ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change 2*D ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨p,hp',hF,hdec⟩ := hD N (by linarith only [hn,hlen]) i u hG hn' start.low
    start.hl start.hb hm hd' j hj' (Real.exp_pos x) h₁ h₂ ht ht₁ ht₂ ht₃
  refine ⟨_,hF,hdec,?_⟩
  funext z
  exact congrArg (raw ht) ((he z).trans (snapshot_match i m u B c hn' j W (segment φ ψ t₀ ht₀) p hp' z (e' z)))

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmScalePeelN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {a z₁ T f : ℝ}

theorem segment_peel_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (interval m r hj hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.peeling x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.peeling x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp

end Critical.Shield.Alarm.OffBall.Source
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass OffBall.Source
open scoped FixedMass Topology InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmScaleThresholdN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {f z₁ c : ℝ}


theorem Peel.segment_estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hf : 0 < f) (hz₁ : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = N → r.Peel f z₁ K c → r.Windows z₁ (c/2) := by
  obtain ⟨K,N₀,hK,hs⟩ := segment_peel_window (L := L) (B := B) W φ ψ m hf hc
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N₀,log_admissible hf] with N hn ht
  intro t₀ ht₀ s v r ho hl h j hj x hx u z hz
  subst N
  exact hs ht₀ ho hn r j hj x hx hz₁ (h j hj x hx) u z ⟨ht.trans hz.1,hz.2⟩

end Critical.Shield.Alarm.Visit.Retained
end

noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmScaleArcCostN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c : ℝ} {n : ℕ}

theorem segment_slot_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hn : 0 < n) (hu : n ≤ 4) :
    ∃ D K A κ γ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 < κ ∧ 0 < γ ∧
      ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
        {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
        v.p.Origin W (segment φ ψ t₀ ht₀) L B → v.p.i.length = l → r.Windows z₁ c → r.SlotPrices n D K A κ γ := by
  obtain ⟨H,g,N₀,hH,hg,ht⟩ := OffBall.Source.segment_tape_sources (L := L) (B := B) W φ ψ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  obtain ⟨D,hD,hd⟩ := Force.window_slots hH hg hz₁ hc (le_refl 1)
  obtain ⟨T,b,hT,hb,hb'⟩ := Force.vary_spreads hH hg
  let A := max (32*Real.pi) (2*m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨D,Force.tally A H g n,Force.tally A T b n,Force.pace g,Force.pace b,
    hD,Force.tally_nonneg hH _ _ _,Force.tally_nonneg hT _ _ _,
    Force.pace_pos hg,Force.pace_pos hb,?_⟩
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,hd,OffBall.Source.jump_slots q,
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with l hl hslots hjump hπ
  intro t₀ ht₀ s v r ho he hv
  subst l
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hD' (j x) : r.velocity j x =
      fun z => r.field j x z * connector (matrixHeat G hG) x * r.field j x z := by
    funext z
    rw [velocity,ha]
  have haux (j : ℕ) (hj : j ≤ r.k) (x) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      OffBall.Source.HasTape W (segment φ ψ t₀ ht₀) m v.p j (Real.exp x) H g
        (OffBall.Source.raw (Force.peeling x) ∘ r.field j x) ∧
      m.padding (segment φ ψ t₀ ht₀) v.p.i v.p.r j ≤ A*Real.exp x := by
    obtain ⟨h₁,h₂⟩ := OffBall.Source.interval m r hj hx
    have hj' := (hj.trans r.prior).trans_lt v.inside
    have hp := (Force.pad_tape ho hj' h₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
    have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
    have hi : 4*(radiusTime x/16) ≤ 1 := by
      have hh := h₂.trans (v.p.r.unit _ hj')
      unfold radiusTime
      linarith only [hh]
    exact ⟨ht ht₀ ho hl r j hj x hx (Force.peeling x) h₀.le h₀.ge hi,hp⟩
  constructor
  · intro j hj x hx
    obtain ⟨hw,hπ'⟩ := r.small_radii ho hπ hj hx
    obtain ⟨F,_,hF,hf⟩ := (haux j hj x hx).1
    have hm' := r.measurable_velocity ho.regular hj hx
    rw [hD' j x] at hm' ⊢
    refine hslots hG hw hπ' (r.field_symm ho hj hx) (OffBall.Source.field_real r ho hj hx)
      (r.measurable_field ho.regular hj hx) hm' ?_ (hv j hj x hx) n hn hu
    intro z u y
    have hz : OffBall.Source.raw (Force.peeling x) (r.field j x z) =
        F (m.data W (segment φ ψ t₀ ht₀) v.p.i v.p.r j z) := congrFun hf z
    rw [hz,OffBall.Source.edge,neg_mul]
    exact hF.decay _ _ _
  · intro j hj x hx
    obtain ⟨ht',hp⟩ := haux j hj x hx
    exact Force.spread_tape ht' (OffBall.Source.field_real r ho hj hx)
      ((hj.trans r.prior).trans_lt v.inside) (le_max_left _ _) hp hH hg hu
  · intro j hj x hx i
    obtain ⟨ht',hp⟩ := haux j hj x hx
    obtain ⟨hw,hπ'⟩ := r.small_radii ho hπ hj hx
    rw [hD' j x]
    exact hb' W (segment φ ψ t₀ ht₀) hG x hw hπ' _ (r.field_symm ho hj hx) (OffBall.Source.field_real r ho hj hx)
      ht' ((hj.trans r.prior).trans_lt v.inside) A (le_max_left _ _) hp n hu i
  · intro j hj
    refine hjump r ho rfl hj ?_ hn hu
    rw [← OffBall.Source.jump_radius r hj]
    exact (r.small_radii ho hπ hj (r.outgoing hj)).2

end Critical.Shield.Alarm.Visit.Retained
end
