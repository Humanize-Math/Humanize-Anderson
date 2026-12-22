import Critical.ClockCharacterSwitch

/-! All three jump charges follow from the same pointwise and clustering control. -/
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


open TwoLoop.Physical TwoLoop.Return.Difference TwoLoop.Physical.Projection

theorem PeelControl.kinetic_change (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained,
      ∀ j < r.k, let x := r.logRadius (j+1)
        ∀ i l, |shift r j x i l - shift r (j+1) x i l| ≤ 2/N^5 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  have hw := finite_cost (add_nonneg hC hC) (replaceCost_nonneg 1 zero_le_one zero_le_one) hκ
  filter_upwards [h.slot_windows (scope := scope),hp,hw,eventually_ge_atTop (1:ℝ)] with N hs hp hw hN
  intro b hb hh r j hj x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  have hu := (OffBall.Source.interval m r hj.le (r.incoming hj)).2.trans
    (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
  have hd (i k) : |diff (fun p => M r j p x) i k-diff (fun p => M r (j+1) p x) i k| ≤
      1/b.p.i.length^5 := by
    change |Projection.projected μ₀ (r.field j x) (direction i k)/unit-
      Projection.projected μ₀ (r.field (j+1) x) (direction i k)/unit| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
    refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
    rw [abs_sub_comm]
    exact (weight_change _ (r.inputs ho hj (r.outgoing hj)) (r.inputs ho hj.le (r.incoming hj))).trans
      (hw i k hu (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
        (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN (pr.changes j hj)))
  intro i l
  simp only [TwoLoop.Physical.shift,matrix,Matrix.of_apply,Critical.Coordinates.extract]
  have hp := b.p.i.length_pos
  split
  · exact (hd i i).trans (div_le_div_of_nonneg_right one_le_two (by positivity))
  · rw [show 2/b.p.i.length^5 = 2*(1/b.p.i.length^5) by ring,abs_le]
    constructor <;> linarith only [abs_le.mp (hd i i),abs_le.mp (hd l l),abs_le.mp (hd i l),
      show 0 ≤ 1/b.p.i.length^5 by positivity]

theorem PeelControl.switches (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, ∀ {G : KineticMatrix}, matrixCube G (1/8) →
        (∀ i l, G i l = G l i) → 1/2 ≤ Real.sqrt G.det →
        TwoLoop.Physical.Character.Switch r G j (r.logRadius (j+1)) (modeFee N) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.spectral_charges (scope := scope) d)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.kinetic_change (scope := scope) d)
  filter_upwards [h.profile_uniform (scope:=scope) hb d,eventually_ge_atTop A,
    eventually_ge_atTop D,eventually_ge_atTop (10000000000000:ℝ)] with N hp ha hd hn
  intro b hl hv r j hj G hG hs hg
  have he := hA _ (ha.trans hl) b rfl hv r j hj hG
  have hk := hD _ (hd.trans hl) b rfl hv r j hj
  have hu := (OffBall.Source.interval m r hj.le (r.incoming hj)).2.trans
    (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
  have hh := TwoLoop.Physical.Character.switch (hn.trans hl) hG hs hg hu (hp b hl hv r _ hj.le _ (r.incoming hj)).1
    (hp b hl hv r _ hj _ (r.outgoing hj)).1 hk he
  have hN : 0 < N := by linarith only [hn]
  have hm : modeFee b.p.i.length ≤ modeFee N := one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ hN.le hl _)
  exact ⟨fun k => (hh.pair k).trans hm,fun k i l => (hh.axis k i l).trans hm,
    fun k => (hh.cubic k).trans hm⟩

end Critical.Shield.Method
