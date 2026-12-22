import Critical.ClockTreeGain
import Critical.ClockTreeScan
import Critical.ContactSeedSurvey
import Critical.ShortCubicReal

/-! Unweighted third and fourth cumulants on every observed prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix





theorem PeelControl.bare_path (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Bare := by
  obtain ⟨e',h'⟩ := h.prefix
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B d.profiles d.moving
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := (ha n).1
  filter_upwards [hl.eventually hh,h.retained hl ha K hK,h'.lower hl ha,
    seed_height (le_refl 3) hb hl he,seed_height (show 3 ≤ 4 by decide) hb hl he]
      with n hh hp hh' h₃ h₄
  intro r
  refine hh r (he n).origin rfl ?_ (h₃ _) (h₄ _) (hh' _)
  intro j hj x hx z hz
  exact hp _ j hj x hx z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem PeelControl.bare_uniform (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, r.Bare := by
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ ObservedRecord W φ q m L B J rates b.p b.j ∧
      ∃ r : b.Retained, ¬ r.Bare := by
    by_contra h'
    apply hf
    refine ⟨n,fun _ hn b he h₀ r => ?_⟩
    exact not_not.mp fun h'' => h' ⟨b,hn.trans he,h₀,r,h''⟩
  choose v hn ha step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨n,he⟩ := (h.bare_path hb d hl ha).exists
  exact hs n (he _)

theorem PeelControl.cubic_jump (h : PeelControl W φ q m L B J rates e)
    (d : Family m) {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 4) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        rangeAt μ₀ (r.field (j+1) x) (r.field j x) n x ≤ tiny N^2048 * scaling n x := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by omega : 0 < n) hu
  have hw := Spread.weighted (add_nonneg hC hC)
    (replaceCost_nonneg n zero_le_one zero_le_one) hκ hn hu (by decide : 2048+5 ≤ 3072) le_rfl
  filter_upwards [h.slot_windows (scope:=scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r j hj x
  subst N
  have pr := hp r hh.1.origin rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  exact hw (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by omega) hN (pr.changes j hj))

end Critical.Shield.Method

