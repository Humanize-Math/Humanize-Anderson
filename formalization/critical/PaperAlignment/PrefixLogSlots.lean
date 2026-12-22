import PaperAlignment.PrefixLogRows

/-! The entry estimate is valid at each point before the observation.
The same prefix of the noise tape determines the potential and its velocity. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance logSlotTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c : ℝ} {n : ℕ}

open Force.Mean.LogBound
variable {f : ℝ}

def LogWindows (r : Track v) (z₁ c y : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    RoughWindow (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
      v.p.i.length (entry v.p.i.length/2) z₁ c 1

theorem Peel.log_estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hf : 0 < f) (hz₁ : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      v.p.Origin W φ L B → v.p.i.length = N → ∀ y, r.Peel f z₁ K c y → r.LogWindows z₁ (c/2) y := by
  obtain ⟨K,N₀,hK,hs⟩ := peel_window (L := L) (B := B) W φ m hf hc
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N₀,accommodates f] with N hn ht
  intro s v r ho hl y h j hj x hx hxy u z hz
  subst N
  exact hs ho hn r j hj x hx hz₁ (h j hj x hx hxy) u z ⟨ht.trans hz.1,hz.2⟩


local notation "μ" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

def LogSlots (r : Track v) (n : ℕ) (D y : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    Force.SlotBound μ (r.field j x) x n (entry N) ∧
    Force.SlotBound μ (r.velocity j x) x n (D*(entry N)^2)

theorem log_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hn : 0 < n) (hu : n ≤ 4) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
        {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
        v.p.Origin W φ L B → v.p.i.length = l → ∀ y, r.LogWindows z₁ c y → r.LogSlots n D y := by
  obtain ⟨H,g,N₀,hH,hg,ht⟩ := OffBall.Source.Scan.tape_sources (L := L) (B := B) W φ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  obtain ⟨D,hD,hd⟩ := log_window_slots hH hg hz₁ hc (le_refl 1)

  refine ⟨D,hD,?_⟩
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,hd,
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with l hl hslots hπ
  intro s v r ho he y hv
  subst l
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hD' (j x) : r.velocity j x =
      fun z => r.field j x z * connector (matrixHeat G hG) x * r.field j x z := by
    funext z
    rw [velocity,ha]

  intro j hj x hx hxy
  have hh : OffBall.Source.HasTape W φ m v.p j (Real.exp x) H g
      (OffBall.Source.raw (Force.peeling x) ∘ r.field j x) := by
    obtain ⟨h₁,h₂⟩ := r.interval hx
    have hj' := (hj.trans r.prior).trans_lt v.inside
    have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
    have hi : 4*(radiusTime x/16) ≤ 1 := by
      have hh := h₂.trans (v.p.r.unit _ hj')
      unfold radiusTime
      linarith only [hh]
    exact ht ho hl r j hj x hx (Force.peeling x) h₀.le h₀.ge hi

  obtain ⟨hw,hπ'⟩ := r.small_radii ho hπ hj hx
  obtain ⟨F,_,hF,hf⟩ := hh
  have hm' := r.measurable_velocity ho.regular hj hx
  rw [hD' j x] at hm' ⊢
  refine hslots hG hw hπ' (r.field_symm ho hj hx) (OffBall.Source.Scan.field_real r ho hj hx)
    (r.measurable_field ho.regular hj hx) hm' ?_ (hv j hj x hx hxy) n hn hu
  intro z u y
  have hz : OffBall.Source.raw (Force.peeling x) (r.field j x z) =
      F (m.data W φ v.p.i v.p.r j z) := congrFun hf z
  rw [hz,OffBall.Source.edge,neg_mul]
  exact hF.decay _ _ _


end Critical.Shield.Alarm.OffBall.Source.Scan.Track
