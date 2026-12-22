import Critical.ClockTreeTrack

/-! Total price of the three-point defect including the initial layer and all jumps. -/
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

namespace Angular
open Alarm.Mass.Force.Mean PairPath

open Tree


theorem combined {P Q C D E n o : ℝ} (hn : 1 ≤ N) (ho : o ≤ t)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (he : 0 ≤ E) (hk : n ≤ P*N) :
    Q*tiny N^1005 * scaling 3 o +
      Tree.envelope (C*tiny N^1262) (D*tiny N^1005*Real.exp o) t +
      n*(E*tiny N^2048)*scaling 3 t ≤
      ((C+P*E)*tiny N^1262+(Q+D)*tiny N^1005 * Real.exp (-(t-o)))*radiusTime t := by
  have hn' := zero_lt_one.trans_le hn
  have hu := tiny_pos hn'
  have hj : n * tiny N^2048 ≤ P * tiny N^1262 := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    have h₀ : N*tiny N^2048 = tiny N^1536 := by
      rw [show (2048:ℕ) = 512+1536 by decide,pow_add,← mul_assoc,tiny_512 hn',
        mul_inv_cancel₀ hn'.ne',one_mul]
    rw [mul_assoc,h₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.le (tiny_small hn)
      (by decide)) hp
  have h₀ : Real.exp (-(t-o))*scaling 3 t = Real.exp o*Real.exp t := by
    change Real.exp (-(t-o))*Real.exp t^2 = _
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast; ring_nf
  have h₁ : scaling 3 o ≤ Real.exp o*Real.exp t := by
    change Real.exp o^2 ≤ _
    rw [sq]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ho) (Real.exp_pos _).le
  rw [Tree.envelope,show radiusTime t = scaling 3 t from rfl]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ Q*tiny N^1005 by positivity),
    mul_le_mul_of_nonneg_right hj (mul_nonneg he (scaling_pos 3 t).le),
    congrArg (fun y => (Q+D)*tiny N^1005*y) h₀]

local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem load (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ (r : b.Retained) (z : Record.Box), b.p.a = HeatVectors.a z →
      ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        (∫ p, ‖Tree.delta μ₀ (r.field j t) z t t p‖) ≤
          (C*tiny N^1262+D*tiny N^1005 * Real.exp (-(t-r.logRadius 0)))*radiusTime t := by
  obtain ⟨C,D,hC,hD,hm⟩ := observed_track (scope:=scope) h hb d
  have hp := q.setup.loss.pos
  have hK : 0 ≤ K₀ := by positivity
  refine ⟨C+q.setup.loss.K*(1+12*K₀),1+6*K₀^2+D,by positivity,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with N hu hN
  intro b hlen hv r z hz j hj t ht
  subst N
  have ho := hv.1.origin
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans b.inside.le)).trans
      (b.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  have hr := (hu b rfl hv r z hz).right j hj ht
  rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same ht] at hr
  exact hr.trans (combined hN ((r.before hj).trans ht.1) hp.le (by positivity) (by positivity) hk)

end Angular
end Critical.Shield.Method

