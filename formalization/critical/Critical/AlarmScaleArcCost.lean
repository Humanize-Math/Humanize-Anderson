import Critical.AlarmScaleWindow
import Critical.AlarmScaleThreshold
import Critical.AlarmScaleJumps
import Critical.AlarmScaleActual

/-! The estimates apply to the actual derivative and each actual jump.
The constants are chosen uniformly before the stage and sample. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance scaleArcCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {z₁ c : ℝ} {n : ℕ}

local notation "μ" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

structure SlotPrices (r : v.Retained) (n : ℕ) (D K A κ γ : ℝ) : Prop where
  slots : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.SlotBound μ (r.field j x) x n (Force.slotSize N) ∧
    Force.SlotBound μ (r.velocity j x) x n (D*(Force.slotSize N)^2)
  kernel : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.Spread κ (Real.exp x) K (Force.tensor (I := Fin n) μ (r.field j x) x)
  flux : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), ∀ i : Fin n,
    Force.Spread γ (Real.exp x) A
      (physicalHeatCumulant μ (Force.peeling x) (Force.vary (r.field j x) (r.velocity j x) i))
  changes : ∀ j < r.k, let x := r.logRadius (j+1)
    Force.Changes μ (r.field (j+1) x) (r.field j x) x n (N^(-6:ℝ))

theorem slot_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles)
    (hz₁ : 0 < z₁) (hc : 0 < c) (hn : 0 < n) (hu : n ≤ 4) :
    ∃ D K A κ γ : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 < κ ∧ 0 < γ ∧
      ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
        {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
        v.p.Origin W φ L B → v.p.i.length = l → r.Windows z₁ c → r.SlotPrices n D K A κ γ := by
  obtain ⟨H,g,N₀,hH,hg,ht⟩ := OffBall.Source.tape_sources (L := L) (B := B) W φ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  obtain ⟨D,hD,hd⟩ := Force.window_slots hH hg hz₁ hc (le_refl 1)
  obtain ⟨T,b,hT,hb,hb'⟩ := Force.vary_spreads hH hg
  let A := max (32*Real.pi) (2*m.separation φ L B)
  refine ⟨D,Force.tally A H g n,Force.tally A T b n,Force.pace g,Force.pace b,
    hD,Force.tally_nonneg hH _ _ _,Force.tally_nonneg hT _ _ _,
    Force.pace_pos hg,Force.pace_pos hb,?_⟩
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,hd,OffBall.Source.jump_slots q,
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with l hl hslots hjump hπ
  intro s v r ho he hv
  subst l
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hD' (j x) : r.velocity j x =
      fun z => r.field j x z * connector (matrixHeat G hG) x * r.field j x z := by
    funext z
    rw [velocity,ha]
  have haux (j : ℕ) (hj : j ≤ r.k) (x) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      OffBall.Source.HasTape W φ m v.p j (Real.exp x) H g
        (OffBall.Source.raw (Force.peeling x) ∘ r.field j x) ∧
      m.padding φ v.p.i v.p.r j ≤ A*Real.exp x := by
    obtain ⟨h₁,h₂⟩ := OffBall.Source.interval m r hj hx
    have hj' := (hj.trans r.prior).trans_lt v.inside
    have hp := (Force.pad_tape ho hj' h₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
    have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
    have hi : 4*(radiusTime x/16) ≤ 1 := by
      have hh := h₂.trans (v.p.r.unit _ hj')
      unfold radiusTime
      linarith only [hh]
    exact ⟨ht ho hl r j hj x hx (Force.peeling x) h₀.le h₀.ge hi,hp⟩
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
        F (m.data W φ v.p.i v.p.r j z) := congrFun hf z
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
    exact hb' W φ hG x hw hπ' _ (r.field_symm ho hj hx) (OffBall.Source.field_real r ho hj hx)
      ht' ((hj.trans r.prior).trans_lt v.inside) A (le_max_left _ _) hp n hu i
  · intro j hj
    refine hjump r ho rfl hj ?_ hn hu
    rw [← OffBall.Source.jump_radius r hj]
    exact (r.small_radii ho hπ hj (r.outgoing hj)).2

end Critical.Shield.Alarm.Visit.Retained
