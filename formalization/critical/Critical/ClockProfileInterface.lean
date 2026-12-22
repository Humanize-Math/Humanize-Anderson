import Critical.ClockProfileBoth

/-! The two interface costs come from the same spatial audit of the actual cut inputs. -/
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


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem PeelControl.slot_windows (h : PeelControl W φ q m L B J rates e) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, r.Windows (min e.z 1) (e.c/2) := by
  obtain ⟨K,hK,hs⟩ := Visit.Retained.Peel.estimates W φ m (L+1) B
    e.strength (min_le_right e.z 1) e.rate
  filter_upwards [h K hK,hs] with N hn hs
  intro b hN ha r
  refine hs r ha.1.origin hN ?_
  intro j hj x hx z hz
  obtain ⟨he,hp,hb⟩ := ha
  have hh := hj.trans r.prior
  have ht := scan_arc hh (retained_arc r hj hx)
  have hc := (hn b.p hN he j (hh.trans b.inside.le) x ht
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) x ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hh))).2
  rw [PeelPoints,retained_field he.origin r hj hx] at hc
  exact hc z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem PeelControl.jump_matrices (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ {G : KineticMatrix}, matrixCube G (1/8) → 0 < Real.sqrt G.det →
      ∀ j < r.k, let x := r.logRadius (j+1)
        |TwoLoop.Physical.T r (j+1) G x - TwoLoop.Physical.T r j G x| ≤ 4*(1/N^5) := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  have hw := finite_cost (add_nonneg hC hC) (replaceCost_nonneg 1 zero_le_one zero_le_one) hκ
  filter_upwards [h.slot_windows (scope := scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r G hG hg j hj x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  have hu := (OffBall.Source.interval m r hj.le (r.incoming hj)).2.trans
    (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
  exact projected_trace hG hg (r.inputs ho hj (r.outgoing hj)) (r.inputs ho hj.le (r.incoming hj))
    (fun i l => hw i l hu (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
      (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN (pr.changes j hj)))

end Critical.Shield.Method
