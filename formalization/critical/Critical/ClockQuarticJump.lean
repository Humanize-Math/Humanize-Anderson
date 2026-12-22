import Critical.ClockQuarticEngine

/-! Summed jump control for the fourth-order Fourier remainder of the one-slot mean. -/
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



theorem PeelControl.quartic_jump (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j < r.k, ∀ {G : KineticMatrix}, matrixCube G (1/8) →
        ∀ k, let x := r.logRadius (j+1)
          |Quartic.state r G k (j+1) x-Quartic.state r G k j x| ≤ 1/N^4 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 1) (by decide)
  have hw := Mean.read_small (add_nonneg hC hC)
    (replaceCost_nonneg 1 zero_le_one zero_le_one) hκ
    (by decide : 2560+5 ≤ 3072) le_rfl
  filter_upwards [h.slot_windows (scope := scope),hp,hw,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*Quartic.price)] with N hs hp hw hN hn
  intro b hb hh r j hj G hG k x
  subst N
  have ho := hh.1.origin
  have pr := hp r ho rfl (hs b rfl hh r)
  have h₁ := pr.kernel _ hj.le _ (r.incoming hj)
  have h₂ := pr.kernel _ hj _ (r.outgoing hj)
  have hi := r.inputs ho hj.le (r.incoming hj)
  have hi' := r.inputs ho hj (r.outgoing hj)
  have h₀ := Mean.PairPath.input_limited hi 1
  have h₃ := Mean.PairPath.input_limited hi' 1
  have hu := hw ((h₃.cont (supply P) (peeling x)).sub (h₀.cont (supply P) (peeling x)))
    (h₂.diff h₁) ((pr.slots _ hj.le _ (r.incoming hj)).1.jump
    (pr.slots _ hj _ (r.outgoing hj)).1 (by decide) hN (pr.changes j hj))
  rw [TwoLoop.Physical.Projection.tiny_fifth b.p.i.length_pos] at hu
  let F := fun l => M r (j+1) l x - M r j l x
  have hev (l) : F (-l) = F l := by
    unfold F
    rw [even_mode ho hj (r.outgoing hj),even_mode ho hj.le (r.incoming hj)]
  let X := fun z => Mean.first μ₀ (r.field (j+1) x) x z - Mean.first μ₀ (r.field j x) x z
  have he : Quartic.Models x F X := (Quartic.model_first h₃
    (r.stationary ho d.moving hj (r.outgoing hj)) hi'.symm).sub
      (Quartic.model_first h₀ (r.stationary ho d.moving hj.le (r.incoming hj)) hi.symm)
  have ht := Mass.pos x
  have htx : radiusTime x ≤ 1 := (r.smooth_times hj.le (r.incoming hj)).2.trans
    (b.p.r.unit _ ((hj.le.trans r.prior).trans_lt b.inside))
  have hc : Continuous X := (Mean.first_cont _ x h₃).sub (Mean.first_cont _ x h₀)
  rw [Quartic.state,Quartic.state,← Quartic.observed_sub]
  have hfee : Mean.rawCost x X ≤ 1 / b.p.i.length^5 := hu
  have hprice := Quartic.price_pos
  have hpos := b.p.i.length_pos
  refine (he.price_bound hc hev hG (by linarith only [ht] : radiusTime x ≤ 2*radiusTime x)
    htx k).trans ((mul_le_mul_of_nonneg_left hfee (by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1/b.p.i.length^5)).trans_eq
    (by field_simp; ring)

end Critical.Shield.Method
