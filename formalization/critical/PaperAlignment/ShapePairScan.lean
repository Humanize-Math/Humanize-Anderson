import Critical.MeanScanOne
import Critical.PairPostSupply
import PaperAlignment.ShapeCellPulse

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

open OffBall.Source.Boot
local notation "μ₀" => (law P : Measure (Space Ω))


theorem segment_scan_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.Origin W (segment φ χ t₀ ht₀) L B → b.p.i.length = N →
      ∀ (r : Track b) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Spread γ (Real.exp x) C (tensor (I := Fin 2) μ₀ (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := segment_tape_sources (L := L) (B := B) W φ χ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨tally A H γ 2,pace γ,tally_nonneg hH _ _ _,pace_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hlen
  intro t₀ ht₀ s b ho he r j hj x hx
  subst N
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt b.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (b.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ht₀ ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ (by decide)

theorem segment_scan_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.Origin W (segment φ χ t₀ ht₀) L B → b.p.i.length = N →
      ∀ (r : Track b) (j : ℕ), j ≤ r.k →
      ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Spread γ (Real.exp x) C (tensor (I := Fin 1) μ₀ (r.field j x) x) := by
  obtain ⟨H,γ,N₀,hH,hγ,hs⟩ := segment_tape_sources (L := L) (B := B) W φ χ m hm
    (by norm_num : (0:ℝ)<1/16) (1/16)
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨tally A H γ 1,pace γ,tally_nonneg hH _ _ _,pace_pos hγ,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hlen
  intro t₀ ht₀ s b ho he r j hj x hx
  subst N
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt b.inside
  have hp := (pad_tape ho hj' h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  have h₀ : 1/16*(Real.exp x)^2 = radiusTime x/16 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    have hu := h₂.trans (b.p.r.unit _ hj')
    unfold radiusTime
    linarith only [hu]
  exact spread_tape (hs ht₀ ho hlen r j hj x hx (peeling x) h₀.le h₀.ge ht)
    (field_real r ho hj hx) hj' (le_max_left _ _) hp hH hγ (by decide)

end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segOutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}


theorem segment_outgoing_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = l → ∀ j < a.r.k,
      ∀ {x : ℝ}, radiusTime x = a.r.t (j+1) →
      Nonempty (Post a j x) ∧
        Force.Spread γ (Real.exp x) K (Force.tensor (I := Fin 2) (supply P) (courseField a (j+1) x) x) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := segment_post_supply W φ χ m L B hm
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨Force.tally A H γ 2,Force.pace γ,Force.tally_nonneg hH _ _ _,Force.pace_pos hγ,?_⟩
  filter_upwards [hh] with l hl
  intro t₀ ht₀ a ho he j hj x hx
  obtain ⟨⟨p⟩,hp⟩ := hl ht₀ ho he j hj hx
  have hu : a.r.t j ≤ (Real.exp x)^2 := (a.r.step _ hj).1.trans_eq hx.symm
  have ht := (Force.pad_tape ho hj hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  exact ⟨⟨p⟩,Force.spread_tape hp (p.real ho) hj (le_max_left _ _) ht hH hγ (by decide)⟩

theorem segment_outgoing_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hm : m.Profiles) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ᶠ l in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m},
      a.Origin W (segment φ χ t₀ ht₀) L B → a.i.length = l → ∀ j < a.r.k,
      ∀ {x : ℝ}, radiusTime x = a.r.t (j+1) →
      Nonempty (Post a j x) ∧
        Force.Spread γ (Real.exp x) K (Force.tensor (I := Fin 1) (supply P) (courseField a (j+1) x) x) := by
  obtain ⟨H,γ,hH,hγ,hh⟩ := segment_post_supply W φ χ m L B hm
  let A := max (32*Real.pi) (2*m.separation (segment φ χ 0 ⟨le_rfl,zero_le_one⟩) L B)
  refine ⟨Force.tally A H γ 1,Force.pace γ,Force.tally_nonneg hH _ _ _,Force.pace_pos hγ,?_⟩
  filter_upwards [hh] with l hl
  intro t₀ ht₀ a ho he j hj x hx
  obtain ⟨⟨p⟩,hp⟩ := hl ht₀ ho he j hj hx
  have hu : a.r.t j ≤ (Real.exp x)^2 := (a.r.step _ hj).1.trans_eq hx.symm
  have ht := (Force.pad_tape ho hj hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right (32*Real.pi) _) (Real.exp_pos _).le)
  exact ⟨⟨p⟩,Force.spread_tape hp (p.real ho) hj (le_max_left _ _) ht hH hγ (by decide)⟩

end Critical.Shield.Alarm.OffBall.Source
