import PaperAlignment.PrefixWidth
import PaperAlignment.PrefixWindows
import Critical.PairPrefixTapes

/-! Lift point tails to a window of controlled radius with the specified heat parameter. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinTailsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {a z₁ T f : ℝ}

theorem peel_window_σ (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q ζ₀.pos
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (half_pos ζ₀.pos)
  obtain ⟨E,hE,hs⟩ := Selection.thermal_modulus hD ζ₀.pos ζ₀.bound
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(σₕ * radiusTime x) ≤ 1 := by
    exact Force.short_unit (h₂.trans (v.p.r.unit _ hj'))
  have he := h r ho hj hx hw hπ (Force.short_time x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.short_time x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.short_time x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp


namespace Track
variable {W φ m}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c y : ℝ}

def Peel_σ (r : Track v) (f z₁ K c y : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    SmallPoints (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
      v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K c

def Windows_σ (r : Track v) (z₁ c y : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    RoughWindow (supply P) (r.field j x) (Force.short_time x) (Real.exp x)
      v.p.i.length (Force.slotSize v.p.i.length/2) z₁ c 1

theorem Peel_σ.estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hf : 0 < f) (hz₁ : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = N → ∀ y, r.Peel_σ f z₁ K c y → r.Windows_σ z₁ (c/2) y := by
  obtain ⟨K,N₀,hK,hs⟩ := peel_window_σ (L := L) (B := B) W φ m hf hc
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N₀,Visit.Retained.log_admissible hf] with N hn ht
  intro s v r ho hl y h j hj x hx hxy u z hz
  subst N
  exact hs ho hn r j hj x hx hz₁ (h j hj x hx hxy) u z ⟨ht.trans hz.1,hz.2⟩


end Track
end Critical.Shield.Alarm.OffBall.Source.Scan
