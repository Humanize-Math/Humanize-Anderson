import Critical.PairSourcePrices
import Critical.PairPrefixPrices
import PaperAlignment.ShapeCellPrior

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open TwoLoop.Return.FinitePart
open scoped FixedMass InnerProductSpace Topology
local instance segSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c : ℝ} {n : ℕ}

local notation "μ" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length


variable {f : ℝ}
theorem Peel.segment_estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hf : 0 < f) (hz₁ : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N₁ in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = N₁ → ∀ y, r.Peel f z₁ K c y → r.Windows z₁ (c/2) y := by
  obtain ⟨K,N₁₀,hK,hs⟩ := segment_peel_window (L := L) (B := B) W φ χ m hf hc
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N₁₀,Visit.Retained.log_admissible hf] with N₁ hn ht
  intro t₀ ht₀ s v r ho hl y h j hj x hx hxy u z hz
  subst N₁
  exact hs ht₀ ho hn r j hj x hx hz₁ (h j hj x hx hxy) u z ⟨ht.trans hz.1,hz.2⟩

theorem segment_slot_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hn : 0 < n) (hu : n ≤ 4) :
    ∃ D K A κ γ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 < κ ∧ 0 < γ ∧
      ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
        {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
        v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l → ∀ y, r.Windows z₁ c y → r.SlotPrices n D K A κ γ y := by
  obtain ⟨H,g,N₀,hH,hg,ht⟩ := OffBall.Source.Scan.segment_tape_sources (L := L) (B := B) W φ χ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  obtain ⟨D,hD,hd⟩ := Force.window_slots hH hg hz₁ hc (le_refl 1)
  obtain ⟨T,b,hT,hb,hb'⟩ := Force.vary_spreads hH hg
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨D,Force.tally A H g n,Force.tally A T b n,Force.pace g,Force.pace b,
    hD,Force.tally_nonneg hH _ _ _,Force.tally_nonneg hT _ _ _,
    Force.pace_pos hg,Force.pace_pos hb,?_⟩
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,hd,OffBall.Source.Scan.jump_slots q,
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with l hl hslots hjump hπ
  intro t₀ ht₀ s v r ho he y hv
  subst l
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hD' (j x) : r.velocity j x =
      fun z => r.field j x z * connector (matrixHeat G hG) x * r.field j x z := by
    funext z
    rw [velocity,ha]
  have haux (j : ℕ) (hj : j ≤ r.k) (x) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      OffBall.Source.HasTape W (segment φ χ t₀ ht₀) m v.p j (Real.exp x) H g
        (OffBall.Source.raw (Force.peeling x) ∘ r.field j x) ∧
      m.padding (segment φ χ t₀ ht₀) v.p.i v.p.r j ≤ A*Real.exp x := by
    obtain ⟨h₁,h₂⟩ := r.interval hx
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
  · intro j hj x hx hxy
    obtain ⟨hw,hπ'⟩ := r.small_radii ho hπ hj hx
    obtain ⟨F,_,hF,hf⟩ := (haux j hj x hx).1
    have hm' := r.measurable_velocity ho.regular hj hx
    rw [hD' j x] at hm' ⊢
    refine hslots hG hw hπ' (r.field_symm ho hj hx) (OffBall.Source.Scan.field_real r ho hj hx)
      (r.measurable_field ho.regular hj hx) hm' ?_ (hv j hj x hx hxy) n hn hu
    intro z u y
    have hz : OffBall.Source.raw (Force.peeling x) (r.field j x z) =
        F (m.data W (segment φ χ t₀ ht₀) v.p.i v.p.r j z) := congrFun hf z
    rw [hz,OffBall.Source.edge,neg_mul]
    exact hF.decay _ _ _
  · intro j hj x hx
    obtain ⟨ht',hp⟩ := haux j hj x hx
    exact Force.spread_tape ht' (OffBall.Source.Scan.field_real r ho hj hx)
      ((hj.trans r.prior).trans_lt v.inside) (le_max_left _ _) hp hH hg hu
  · intro j hj x hx i
    obtain ⟨ht',hp⟩ := haux j hj x hx
    obtain ⟨hw,hπ'⟩ := r.small_radii ho hπ hj hx
    rw [hD' j x]
    exact hb' W (segment φ χ t₀ ht₀) hG x hw hπ' _ (r.field_symm ho hj hx) (OffBall.Source.Scan.field_real r ho hj hx)
      ht' ((hj.trans r.prior).trans_lt v.inside) A (le_max_left _ _) hp n hu i
  · intro j hj
    refine hjump r ho rfl hj ?_ hn hu
    rw [← OffBall.Source.Scan.jump_radius r hj]
    exact (r.small_radii ho hπ hj (r.outgoing hj)).2

theorem segment_advance_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel f z₁ K c y →
      r.Advance (Force.tiny l^760) (Force.tiny l^1800) y := by
  obtain ⟨K,hK,hs⟩ := Peel.segment_estimates W φ χ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,hD,hC,hA,hκ,hγ,h⟩ :=
    segment_slot_prices W φ χ m L B hm ht (half_pos hc) (by decide : 0 < 2) (by decide)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,track_costs hC hD hA hκ hγ m P] with l he hh hv
  intro t₀ ht₀ s v r ho hl y hy hp
  exact hv r hl y hy (hh ht₀ r ho hl y (he ht₀ r ho hl y hp))

open Force Force.Mean Force.Mean.PairPath
theorem segment_path_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    {f : ℝ} (hf : 0 < f) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    {a : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 4) (ha : a+2 ≤ 255*(n+1)) (o : PairPath.Order n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W (segment φ χ t₀ ht₀) L B → v.p.i.length = l → ∀ y, r.logRadius r.k ≤ y → r.Peel f z₁ K c y →
      r.Speed o y (tiny l^a) ∧ r.Steps o (tiny l^1800) := by
  obtain ⟨K,hK,hs⟩ := Peel.segment_estimates W φ χ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,hD,hC,hA,hκ,hγ,h⟩ :=
    segment_slot_prices W φ χ m L B hm ht (half_pos hc) (by omega) hn'
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,h,path_costs hC hD hA hκ hγ m P hn hn' ha o] with l he hh hv
  intro t₀ ht₀ s v r ho hl y hy hp
  exact hv r hl y hy (hh ht₀ r ho hl y (he ht₀ r ho hl y hp))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
