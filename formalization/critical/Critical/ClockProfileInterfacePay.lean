import Critical.ClockProfileInterface

/-! Pay all jumps at once under the same prefix assumption as the running covariance estimate. -/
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


theorem PeelControl.jump_pair (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        |r.profile (j+1) x - r.profile j x| ≤ 1/N^5 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 2) (by decide)
  have hw := Spread.weighted (add_nonneg hC hC)
    (replaceCost_nonneg 2 zero_le_one zero_le_one) hκ le_rfl (by decide : 2 ≤ 4)
    (by decide : 2560+5 ≤ 3072) le_rfl
  filter_upwards [h.slot_windows (scope := scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r j hj x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  have hu := hw (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN (pr.changes j hj))
  rw [scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one,tiny_fifth b.p.i.length_pos] at hu
  exact pair_charge (r.inputs ho hj (r.outgoing hj)) (r.inputs ho hj.le (r.incoming hj)) hu

theorem PeelControl.jump_pay (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ {G : KineticMatrix}, matrixCube G (1/8) →
      1/2 ≤ Real.sqrt G.det → TwoLoop.Physical.Segments.Changes (r := r) (G := G) (N := N) := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h.jump_matrices (scope := scope) d)
  obtain ⟨K,hk⟩ := eventually_atTop.mp (h.jump_pair (scope := scope) d)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop K,
    eventually_ge_atTop (4:ℝ)] with N hM hK hN
  intro b hb hh r G hG hg j hj x
  have hv := b.p.i.length_pos
  have hn : 0 < N := by linarith only [hN]
  have hp : 0 < Real.sqrt G.det := by linarith only [hg]
  have h₁ := hm _ (hM.trans hb) b rfl hh r hG hp j hj
  have h₂ := hk _ (hK.trans hb) b rfl hh r j hj
  have he : 4*(1/b.p.i.length^5) ≤ 1/N^4 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ b.p.i.length 4]
    rw [mul_comm 4]
    exact mul_le_mul (pow_le_pow_left₀ hn.le hb 4) (hN.trans hb)
      (by norm_num) (by positivity)
  refine ⟨?_,h₁.trans he⟩
  rw [TwoLoop.Physical.B,TwoLoop.Physical.B,← sub_div,abs_div,abs_of_pos hp]
  exact le_trans ((div_le_iff₀ hp).mpr
    (show |r.profile (j+1) x-r.profile j x| ≤ 4*(1/b.p.i.length^5)*Real.sqrt G.det by
      linarith only [h₂,mul_le_mul_of_nonneg_left hg
        (show 0 ≤ 1/b.p.i.length^5 by positivity),show 0 ≤ 1/b.p.i.length^5 by positivity])) he

end Critical.Shield.Method
