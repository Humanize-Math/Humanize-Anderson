import Critical.ClockManyPath

/-! Joined and binary terms of the fifth derivative are both smaller than the fourth-order budget. -/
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

theorem PeelControl.many_jump (h : PeelControl W φ q m L B J rates e)
    (d : Family m) {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 6) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        rangeAt μ₀ (r.field (j+1) x) (r.field j x) n x ≤ tiny N^2500 * scaling n x := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices_six W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by omega : 0 < n) hu
  have hw := Spread.weighted_six (add_nonneg hC hC)
    (replaceCost_nonneg n zero_le_one zero_le_one) hκ hn hu (by decide : 2500+5 ≤ 3072) le_rfl
  filter_upwards [h.slot_windows (scope:=scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r j hj x
  subst N
  have pr := hp r hh.1.origin rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  exact hw (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by omega) hN (pr.changes j hj))


namespace Angular
open Alarm.Mass.Force.Mean PairPath

theorem fifth_budget {A B C D E F w : ℝ} (hw : 0 < w) (hu : w ≤ 1)
    (ha : A ≤ w^494) (hb : B ≤ w^494) (hc : C ≤ w^1006)
    (hd : D ≤ w^1262) (he : E ≤ w^1518) (hf : F ≤ w^1774)
    (hc' : 0 ≤ C) (hd' : 0 ≤ D) (he' : 0 ≤ E) :
    F+16*(A*E+B*D+C^2) ≤ 49*w^1756 := by
  have h₁ := mul_le_mul ha he he' (pow_nonneg hw.le _)
  have h₂ := mul_le_mul hb hd hd' (pow_nonneg hw.le _)
  have h₃ := pow_le_pow_left₀ hc' hc 2
  rw [← pow_add] at h₁ h₂
  rw [← pow_mul] at h₃
  have hu' {n : ℕ} (h : 1756 ≤ n) := pow_le_pow_of_le_one hw.le hu h
  change B*D ≤ w^1756 at h₂
  linarith only [hf.trans (hu' (by decide)),h₁.trans (hu' (by decide)),h₂,h₃.trans (hu' (by decide))]

theorem fifth_speed (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
        (∫ p : Ends (Fin 5), ‖generator μ₀ (r.field j t) (r.velocity j t) t p‖) ≤
          tiny N^1755 * scaling 5 t := by
  obtain ⟨C,hC,h₀⟩ := fifth_source
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [slot_powers (scope:=scope) h hb d,
    profiles (scope:=scope) h hb d (show 3 ≤ 5 by decide) (by decide),
    profiles (scope:=scope) h hb d (show 3 ≤ 6 by decide) (by decide),
    hs.eventually (eventually_ge_atTop (2*Real.pi)),tiny_margins (C*49),
    eventually_ge_atTop (1:ℝ)] with N hp h₅ h₆ hπ hε hN
  intro b hlen hv r j hj t ht
  subst N
  have ho := hv.1.origin
  have hh := Ioo_subset_Icc_self ht
  obtain ⟨ht₁,hπ⟩ := r.small_radii ho hπ hj hh
  have hi := r.inputs ho hj hh
  have hpres := real_field ho hj hh
  have hsta := r.stationary ho d.moving hj hh
  obtain ⟨G,hG,_,ha⟩ := ho.reference 0
  have hd := velocity_real hi hG ha hpres
  have hc {n : ℕ} (e : Order n) : 0 ≤ fullCost μ₀ (r.field j t) t e :=
    raw_nonneg (n := n) t (curve μ₀ (r.field j t) e t)
  have hu := hp b rfl hv r j hj t hh
  have htiny := tiny_pos b.p.i.length_pos
  have hu' := fifth_budget htiny (tiny_small hN) hu.first hu.second hu.third hu.fourth
    (h₅ b rfl hv r j hj t hh fifthOrder) (h₆ b rfl hv r j hj t hh sixthOrder) (hc _) (hc _) (hc _)
  have h₁ : PairPath.rawCost (n:=5) t
      (relativeSource μ₀ (r.field j t) (r.velocity j t) t fifthOrder) ≤ tiny b.p.i.length^1755 := by
    refine (h₀ hG ha ht₁ hπ hi hpres hsta).trans ((mul_le_mul_of_nonneg_left hu' hC).trans ?_)
    rw [show (1756:ℕ) = 1755+1 by decide,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hε (pow_nonneg htiny.le 1755),pow_nonneg htiny.le 1755]
  have hs₀ := Tree.anchored_generator (μ:=μ₀) (t:=t) (a:=b.p.a) (A:=tiny b.p.i.length^1755)
    fifthOrder (by decide) (r.actual_segment ho hj)
  simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hh] at hs₀
  exact hs₀ hi hpres hd hsta h₁

end Angular
end Critical.Shield.Method

