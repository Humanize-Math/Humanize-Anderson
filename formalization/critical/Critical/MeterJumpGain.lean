import Critical.MeterSlotCost

/-! The Fourier differences and the physical variance across one
insertion both have exponentially small errors. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance meterJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000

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


open TwoLoop.Physical

theorem PeelControl.jump_gain (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, let x := r.logRadius (j+1)
        |r.profile (j+1) x - r.profile j x| ≤ Real.exp (-(c*N)) ∧
        ∀ i l, |TwoLoop.Physical.diff (fun k => M r (j+1) k x) i l -
          TwoLoop.Physical.diff (fun k => M r j k x) i l| ≤ Real.exp (-(c*N)) := by
  obtain ⟨a,ha,hs⟩ := OffBall.Source.jump_slots_gain q
  obtain ⟨T,ht⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨_,C,_,κ,_,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  obtain ⟨_,D,_,η,_,_,hD,_,hη,_,hp'⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 2) (by decide)
  have hw := finite_cost (add_nonneg hC hC) (replaceCost_nonneg 1 zero_le_one zero_le_one) hκ
  have hw' := Spread.weighted (add_nonneg hD hD)
    (replaceCost_nonneg 2 zero_le_one zero_le_one) hη le_rfl (by decide : 2 ≤ 4)
    (by decide : 2560+5 ≤ 3072) le_rfl
  have he : Tendsto (fun n => Real.exp (a*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  refine ⟨5*a,by positivity,?_⟩
  filter_upwards [h.slot_windows (scope := scope),hp,hp',he.eventually hw,he.eventually hw',
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*T),he.eventually_ge_atTop 1,hs]
    with N hn hp hp' hw hw' hN hT hM hs
  intro b hb hh r j hj x
  subst N
  have ho := hh.1.origin
  have hj' := (hj.trans_le r.prior).trans b.inside
  have hπ := (ht b.p.N (by linarith only [hT,ho.high]) b.p.i ho.start.low).patch b.p.r _ hj'
  have heq : Real.exp (-(5*a*b.p.i.length)) = 1/(Real.exp (a*b.p.i.length))^5 := by
    rw [one_div,← Real.exp_nat_mul,Real.exp_neg]
    norm_num
    ring_nf
  rw [heq]
  have hi := r.inputs ho hj (r.outgoing hj)
  have hi' := r.inputs ho hj.le (r.incoming hj)
  constructor
  · have pr := hp' r ho rfl (hn b rfl hh r)
    have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
    have h₂ := pr.kernel _ hj _ (r.outgoing hj)
    have hu := hw' (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.small_change
      (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN hM (hs r ho rfl hj hπ (by decide) (by decide)))
    rw [scaling,show (2*2-4:ℕ) = 0 by decide,pow_zero,mul_one,tiny_fifth (Real.exp_pos _)] at hu
    exact pair_charge hi hi' hu
  · have pr := hp r ho rfl (hn b rfl hh r)
    have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
    have h₂ := pr.kernel _ hj _ (r.outgoing hj)
    have hu := (OffBall.Source.interval m r hj.le (r.incoming hj)).2.trans
      (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
    exact diff_charge hi hi' (fun i l => hw i l hu (h₂.diff h₁)
      ((pr.slots _ hj.le _ (r.incoming hj)).1.small_change
        (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN hM (hs r ho rfl hj hπ (by decide) (by decide))))

end Critical.Shield.Method
